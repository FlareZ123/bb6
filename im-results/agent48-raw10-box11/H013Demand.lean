import H013Ripple

namespace H013Separator

/-- Canonical staircase: a burst of 2^burst bottom calls each time the
input crosses a period of 2^period, with an initial offset below the period. -/
structure DemandShape where
  burst : Nat
  period : Nat
  offset : Nat
  deriving Repr, DecidableEq

def DemandShape.eval (s : DemandShape) (r : Nat) : Nat :=
  2^s.burst * ((r+s.offset)/2^s.period)

def demandShape : List RadixFrame → DemandShape
  | [] => ⟨0,0,0⟩
  | .counter bs::rest =>
    let s := demandShape rest
    ⟨s.burst,bs.length+s.period,bval bs+2^bs.length*s.offset⟩
  | .double::rest =>
    let s := demandShape rest
    match s.period with
    | 0 => ⟨s.burst+1,0,0⟩
    | p+1 => ⟨s.burst,p,s.offset/2⟩

/-- Even mixed sequences of division and doubling collapse exactly to a
single dyadic staircase. This computes the entire future demand function,
not just its value at one selected request count. -/
theorem demandShape_spec (frames : List RadixFrame) :
    (demandShape frames).offset < 2^(demandShape frames).period ∧
    ∀ r, radixDemand frames r=(demandShape frames).eval r := by
  induction frames with
  | nil => simp [demandShape,DemandShape.eval,radixDemand]
  | cons f rest ih =>
    obtain ⟨ho,he⟩ := ih
    cases f with
    | counter bs =>
      let s := demandShape rest
      have hh : bval bs<2^bs.length := bval_bound bs
      have hm := Nat.mul_le_mul_left (2^bs.length) (show s.offset+1≤2^s.period from ho)
      constructor
      · change bval bs+2^bs.length*s.offset<2^(bs.length+s.period)
        rw [Nat.mul_add,Nat.mul_one] at hm
        rw [Nat.pow_add]
        omega
      · intro r
        simp only [radixDemand,he,demandShape,DemandShape.eval,Nat.pow_add]
        have hd := Nat.add_mul_div_left (bval bs+r) (demandShape rest).offset
          (Nat.pow_pos (a := 2) (n := bs.length) (by decide))
        rw [← hd,Nat.div_div_eq_div_mul]
        rw [show bval bs+r+2^bs.length*(demandShape rest).offset = r+(bval bs+2^bs.length*(demandShape rest).offset) by omega]
    | double =>
      rcases hs : demandShape rest with ⟨b,p,o⟩
      simp only [hs] at ho he
      cases p with
      | zero =>
        have hz : o=0 := by simpa using ho
        subst o
        constructor
        · simp [demandShape,hs]
        · intro r
          simp [demandShape,hs,radixDemand,he,DemandShape.eval,Nat.pow_succ]
          ac_rfl
      | succ p =>
        constructor
        · simp only [demandShape,hs]
          change o/2<2^p
          apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2
          simpa [Nat.pow_succ] using ho
        · intro r
          simp only [demandShape,hs,radixDemand,he,DemandShape.eval,Nat.pow_succ]
          have hd := Nat.add_mul_div_left o r (by decide : 0<2)
          rw [Nat.add_comm (2*r) o]
          rw [Nat.mul_comm (2^p) 2,← Nat.div_div_eq_div_mul,hd]
          rw [Nat.add_comm (o/2) r]

def DemandShape.maxSafe (s : DemandShape) (cap : Nat) : Nat :=
  (cap/2^s.burst+1)*2^s.period-1-s.offset

theorem DemandShape.safe_iff (s : DemandShape) (hs : s.offset<2^s.period)
    (r cap : Nat) : s.eval r≤cap ↔ r≤s.maxSafe cap := by
  have hb : 0<2^s.burst := Nat.pow_pos (by decide)
  have hp : 0<2^s.period := Nat.pow_pos (by decide)
  have hm := Nat.mul_le_mul_right (2^s.period) (Nat.succ_le_succ (Nat.zero_le (cap/2^s.burst)))
  simp only [Nat.succ_eq_add_one] at hm
  unfold DemandShape.eval DemandShape.maxSafe
  rw [Nat.mul_comm (2^s.burst),← Nat.le_div_iff_mul_le hb]
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp]
  simp only [Nat.succ_eq_add_one]
  omega

/-- Maximal initial segment before the last binary counter requires an
exceptional normalization. No binary search is needed. -/
def radixSafeLimit (frames : List RadixFrame) (bs : List Bool) : Nat :=
  (demandShape frames).maxSafe ((2^bs.length-1-bval bs)/2)

theorem radixSafeLimit_iff (frames : List RadixFrame) (bs : List Bool) (r : Nat) :
    bval bs+2*radixDemand frames r<2^bs.length ↔ r≤radixSafeLimit frames bs := by
  obtain ⟨ho,he⟩ := demandShape_spec frames
  have hb := bval_bound bs
  rw [he]
  have H := (demandShape frames).safe_iff ho r ((2^bs.length-1-bval bs)/2)
  rw [Nat.le_div_iff_mul_le (by decide : 0<2)] at H
  unfold radixSafeLimit
  rw [← H]
  omega

/-- Number of complete ordinary A pairs before the next pair needs an
exceptional bottom call. This is obtained directly by one integer log2. -/
def radixSafePairs (frames : List RadixFrame) (bs : List Bool) (a : Nat) : Nat :=
  (radixSafeLimit frames bs+2^a).log2-a

theorem radixSafePairs_iff (frames : List RadixFrame) (bs : List Bool) (a r : Nat) :
    bval bs+2*radixDemand frames (baseCount a r)<2^bs.length ↔
      r≤radixSafePairs frames bs a := by
  rw [radixSafeLimit_iff]
  have h := baseCount_spec a r
  have hp : 0<2^a := Nat.pow_pos (by decide)
  have hn : radixSafeLimit frames bs+2^a≠0 := by omega
  have hl := (Nat.le_log2 hn : a+r≤(radixSafeLimit frames bs+2^a).log2 ↔
    2^(a+r)≤radixSafeLimit frames bs+2^a)
  have ha := (Nat.le_log2 hn : a≤(radixSafeLimit frames bs+2^a).log2 ↔
    2^a≤radixSafeLimit frames bs+2^a).2 (by omega)
  unfold radixSafePairs
  omega

/-- Actual A-path through the maximal ordinary counter segment, with
no premise about fit. The next pair leaves the ordinary arithmetic regime. -/
theorem A_radix_to_exception (frames : List RadixFrame) (bs : List Bool)
    (a : Nat) (T : List Nat) (hT : GoodWord T) :
    let r := radixSafePairs frames bs a
    (¬ bval bs+2*radixDemand frames (baseCount a (r+1))<2^bs.length) ∧
    ∃ frames' cs K, RadixUpdate frames (baseCount a r) frames' ∧
      cs.length=bs.length ∧ bval cs=bval bs+2*radixDemand frames (baseCount a r) ∧
      K+10*(radixPop frames'+pop cs)+11*radixWraps frames (baseCount a r)=
        15*r+21*baseCount a r+radixCost frames (baseCount a r)+
          43*radixDemand frames (baseCount a r)+10*(radixPop frames+pop bs) ∧
      Path K ⟨Mode.A,aWord a (radixWord frames (1::(bitsL bs++T))),[]⟩
        ⟨Mode.A,aWord (a+r) (radixWord frames' (1::(bitsL cs++T))),[]⟩ := by
  intro r
  constructor
  · rw [radixSafePairs_iff]
    change ¬ r+1≤r
    omega
  · exact A_radix_binary_range frames a r bs T hT
      ((radixSafePairs_iff frames bs a r).2 (Nat.le_refl r))

#print axioms demandShape_spec
#print axioms radixSafeLimit_iff
#print axioms radixSafePairs_iff
#print axioms A_radix_to_exception
end H013Separator
