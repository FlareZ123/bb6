import H013Seal

namespace H013Separator
open Mode

/-- The arithmetic of ordinary and sealed counters is identical; only
their word encodings and wrap-clock corrections differ. The pass is
arithmetically the identity, so projecting it out preserves demand. -/
inductive ExtendedFrame where
  | counter (bs : List Bool)
  | sealed (bs : List Bool)
  | double
  | pass

def extendedWord : List ExtendedFrame → List Nat → List Nat
  | [],L => L
  | .counter bs::rest,L => counterBlock bs (extendedWord rest L)
  | .sealed bs::rest,L => sealBlock bs (extendedWord rest L)
  | .double::rest,L => 1::0::extendedWord rest L
  | .pass::rest,L => 1::0::1::extendedWord rest L

theorem extended_good (frames : List ExtendedFrame) {L : List Nat} (hi : GoodWord L) :
    GoodWord (extendedWord frames L) := by
  induction frames with
  | nil => exact hi
  | cons f rest ih =>
    cases f with
    | counter bs => exact counterBlock_good bs ih
    | sealed bs => exact sealBlock_good bs ih
    | double => exact good_append (L := [1,0]) (by simp [GoodWord,allowed]) ih
    | pass => exact good_append (L := [1,0,1]) (by simp [GoodWord,allowed]) ih

def extendedRadix : List ExtendedFrame → List RadixFrame
  | [] => []
  | .counter bs::rest => .counter bs::extendedRadix rest
  | .sealed bs::rest => .counter bs::extendedRadix rest
  | .double::rest => .double::extendedRadix rest
  | .pass::rest => extendedRadix rest

def extendedDemand (frames : List ExtendedFrame) (r : Nat) : Nat :=
  radixDemand (extendedRadix frames) r

def extendedCost : List ExtendedFrame → Nat → Nat
  | [],_ => 0
  | .counter bs::rest,r => 43*r+extendedCost rest ((bval bs+r)/2^bs.length)
  | .sealed bs::rest,r => 43*r+extendedCost rest ((bval bs+r)/2^bs.length)
  | .double::rest,r => 21*r+extendedCost rest (2*r)
  | .pass::rest,r => 28*r+extendedCost rest r

def extendedCorrection : List ExtendedFrame → Nat → Nat
  | [],_ => 0
  | .counter bs::rest,r =>
    let q := (bval bs+r)/2^bs.length
    11*q+extendedCorrection rest q
  | .sealed bs::rest,r =>
    let q := (bval bs+r)/2^bs.length
    15*q+extendedCorrection rest q
  | .double::rest,r => extendedCorrection rest (2*r)
  | .pass::rest,r => extendedCorrection rest r

def extendedPop : List ExtendedFrame → Nat
  | [] => 0
  | .counter bs::rest => pop bs+extendedPop rest
  | .sealed bs::rest => pop bs+extendedPop rest
  | .double::rest => extendedPop rest
  | .pass::rest => extendedPop rest

inductive ExtendedUpdate : List ExtendedFrame → Nat → List ExtendedFrame → Prop where
  | nil (r : Nat) : ExtendedUpdate [] r []
  | counter {bs cs frames frames' r} : cs.length=bs.length →
      bval cs=(bval bs+r)%2^bs.length →
      ExtendedUpdate frames ((bval bs+r)/2^bs.length) frames' →
      ExtendedUpdate (.counter bs::frames) r (.counter cs::frames')
  | sealed {bs cs frames frames' r} : cs.length=bs.length →
      bval cs=(bval bs+r)%2^bs.length →
      ExtendedUpdate frames ((bval bs+r)/2^bs.length) frames' →
      ExtendedUpdate (.sealed bs::frames) r (.sealed cs::frames')
  | double {frames frames' r} : ExtendedUpdate frames (2*r) frames' →
      ExtendedUpdate (.double::frames) r (.double::frames')
  | pass {frames frames' r} : ExtendedUpdate frames r frames' →
      ExtendedUpdate (.pass::frames) r (.pass::frames')

theorem ExtendedUpdate.same_length {frames frames' r} (h : ExtendedUpdate frames r frames') :
    frames'.length=frames.length := by
  induction h <;> simp_all

theorem ExtendedUpdate.project {frames frames' r} (h : ExtendedUpdate frames r frames') :
    RadixUpdate (extendedRadix frames) r (extendedRadix frames') := by
  induction h with
  | nil r => exact .nil _
  | counter hl hv hu ih => exact .counter hl hv ih
  | sealed hl hv hu ih => exact .counter hl hv ih
  | double hu ih => exact .double ih
  | pass hu ih => exact ih

theorem ExtendedUpdate.demand_add {frames frames' r} (h : ExtendedUpdate frames r frames') (s : Nat) :
    extendedDemand frames (r+s)=extendedDemand frames r+extendedDemand frames' s :=
  h.project.demand_add s

theorem extendedDemand_zero (frames : List ExtendedFrame) :
    extendedDemand frames 0=0 := radixDemand_zero _

theorem extended_range (frames : List ExtendedFrame) (r : Nat) {k L M}
    (ht : FIter (extendedDemand frames r) k L M) (hi : GoodWord L) :
    ∃ frames' K, ExtendedUpdate frames r frames' ∧
      K+10*extendedPop frames'+extendedCorrection frames r=
        extendedCost frames r+10*extendedPop frames+k ∧
      FIter r K (extendedWord frames L) (extendedWord frames' M) := by
  induction frames generalizing r k L M with
  | nil => exact ⟨[],k,.nil _,by simp [extendedPop,extendedCorrection,extendedCost],ht⟩
  | cons f rest ih =>
    cases f with
    | counter bs =>
      obtain ⟨rest',k1,hu,hk,h1⟩ := ih ((bval bs+r)/2^bs.length) ht hi
      obtain ⟨cs,K,hl,hv,hc,h2⟩ := counterBlock_range_div r bs h1 (extended_good rest hi)
      refine ⟨.counter cs::rest',K,.counter hl hv hu,?_,h2⟩
      simp only [extendedPop,extendedCorrection,extendedCost,Nat.mul_add]
      omega
    | sealed bs =>
      obtain ⟨rest',k1,hu,hk,h1⟩ := ih ((bval bs+r)/2^bs.length) ht hi
      obtain ⟨cs,K,hl,hv,hc,h2⟩ := sealBlock_range_div r bs h1 (extended_good rest hi)
      refine ⟨.sealed cs::rest',K,.sealed hl hv hu,?_,h2⟩
      simp only [extendedPop,extendedCorrection,extendedCost,Nat.mul_add]
      omega
    | double =>
      obtain ⟨rest',k1,hu,hk,h1⟩ := ih (2*r) ht hi
      refine ⟨.double::rest',21*r+k1,.double hu,?_,?_⟩
      · simp only [extendedPop,extendedCorrection,extendedCost]; omega
      · exact h1.double_lift (extended_good rest hi)
    | pass =>
      obtain ⟨rest',k1,hu,hk,h1⟩ := ih r ht hi
      refine ⟨.pass::rest',28*r+k1,.pass hu,?_,?_⟩
      · simp only [extendedPop,extendedCorrection,extendedCost]; omega
      · have ht1 : NormIter Reply.f (1*r) k1 (extendedWord rest L) (extendedWord rest' M) := by
          simpa using h1.toNormF
        simpa [extendedWord] using (F101_typed.lift ht1 (extended_good rest hi)).toF

theorem extended_binary_range (frames : List ExtendedFrame) (r : Nat) (bs : List Bool)
    (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+2*extendedDemand frames r<2^bs.length) :
    ∃ frames' cs K, ExtendedUpdate frames r frames' ∧ cs.length=bs.length ∧
      bval cs=bval bs+2*extendedDemand frames r ∧
      K+10*(extendedPop frames'+pop cs)+extendedCorrection frames r=
        extendedCost frames r+43*extendedDemand frames r+10*(extendedPop frames+pop bs) ∧
      FIter r K (extendedWord frames (1::(bitsL bs++T)))
        (extendedWord frames' (1::(bitsL cs++T))) := by
  obtain ⟨cs,k,hl,hv,hk,h1⟩ := binary_range_tail (extendedDemand frames r) bs T hT hfit
  have hg : GoodWord (1::(bitsL bs++T)) :=
    good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT)
  obtain ⟨frames',K,hu,hc,h2⟩ := extended_range frames r h1 hg
  exact ⟨frames',cs,K,hu,hl,hv,by omega,h2⟩

theorem A_extended_binary_range (frames : List ExtendedFrame) (a r : Nat)
    (bs : List Bool) (T : List Nat) (hT : GoodWord T)
    (hfit : bval bs+2*extendedDemand frames (baseCount a r)<2^bs.length) :
    ∃ frames' cs K, ExtendedUpdate frames (baseCount a r) frames' ∧
      cs.length=bs.length ∧ bval cs=bval bs+2*extendedDemand frames (baseCount a r) ∧
      K+10*(extendedPop frames'+pop cs)+extendedCorrection frames (baseCount a r)=
        15*r+21*baseCount a r+extendedCost frames (baseCount a r)+
          43*extendedDemand frames (baseCount a r)+10*(extendedPop frames+pop bs) ∧
      Path K ⟨A,aWord a (extendedWord frames (1::(bitsL bs++T))),[]⟩
        ⟨A,aWord (a+r) (extendedWord frames' (1::(bitsL cs++T))),[]⟩ := by
  obtain ⟨frames',cs,k,hu,hl,hv,hk,h1⟩ :=
    extended_binary_range frames (baseCount a r) bs T hT hfit
  have hg : GoodWord (1::(bitsL bs++T)) :=
    good_append (L := [1]) (by simp [GoodWord,allowed]) (good_append (bits_good bs) hT)
  exact ⟨frames',cs,15*r+21*baseCount a r+k,hu,hl,hv,by omega,
    A_range_of_FIter a r k h1 (extended_good frames hg)⟩

def extendedSafeLimit (frames : List ExtendedFrame) (bs : List Bool) : Nat :=
  radixSafeLimit (extendedRadix frames) bs

def extendedSafePairs (frames : List ExtendedFrame) (bs : List Bool) (a : Nat) : Nat :=
  radixSafePairs (extendedRadix frames) bs a

theorem extendedSafeLimit_iff (frames : List ExtendedFrame) (bs : List Bool) (r : Nat) :
    bval bs+2*extendedDemand frames r<2^bs.length ↔ r≤extendedSafeLimit frames bs :=
  radixSafeLimit_iff (extendedRadix frames) bs r

theorem extendedSafePairs_iff (frames : List ExtendedFrame) (bs : List Bool) (a r : Nat) :
    bval bs+2*extendedDemand frames (baseCount a r)<2^bs.length ↔
      r≤extendedSafePairs frames bs a :=
  radixSafePairs_iff (extendedRadix frames) bs a r

/-- The exact remaining ordinary capacity is debited by the number of
requests already performed. This is valid for arbitrary phases, including
saturation of inner demand exponents and zero-width counter layers. -/
theorem ExtendedUpdate.capacity_sub {frames frames' r} (h : ExtendedUpdate frames r frames')
    {bs cs : List Bool} (hl : cs.length=bs.length)
    (hv : bval cs=bval bs+2*extendedDemand frames r) :
    r+extendedSafeLimit frames' cs=extendedSafeLimit frames bs := by
  have hsame (s : Nat) : r+s≤extendedSafeLimit frames bs ↔ s≤extendedSafeLimit frames' cs := by
    rw [← extendedSafeLimit_iff,← extendedSafeLimit_iff,h.demand_add,hl,hv]
    omega
  have hle := (hsame (extendedSafeLimit frames' cs)).2 (Nat.le_refl _)
  have hge := (hsame (extendedSafeLimit frames bs-r)).1 (by omega)
  omega

theorem A_extended_to_exception (frames : List ExtendedFrame) (bs : List Bool)
    (a : Nat) (T : List Nat) (hT : GoodWord T) :
    let r := extendedSafePairs frames bs a
    (¬ bval bs+2*extendedDemand frames (baseCount a (r+1))<2^bs.length) ∧
    ∃ frames' cs K, ExtendedUpdate frames (baseCount a r) frames' ∧
      cs.length=bs.length ∧ bval cs=bval bs+2*extendedDemand frames (baseCount a r) ∧
      K+10*(extendedPop frames'+pop cs)+extendedCorrection frames (baseCount a r)=
        15*r+21*baseCount a r+extendedCost frames (baseCount a r)+
          43*extendedDemand frames (baseCount a r)+10*(extendedPop frames+pop bs) ∧
      Path K ⟨A,aWord a (extendedWord frames (1::(bitsL bs++T))),[]⟩
        ⟨A,aWord (a+r) (extendedWord frames' (1::(bitsL cs++T))),[]⟩ := by
  intro r
  constructor
  · rw [extendedSafePairs_iff]
    change ¬ r+1≤r
    omega
  · exact A_extended_binary_range frames a r bs T hT
      ((extendedSafePairs_iff frames bs a r).2 (Nat.le_refl r))

#print axioms extended_range
#print axioms extended_binary_range
#print axioms A_extended_binary_range
#print axioms ExtendedUpdate.capacity_sub
#print axioms A_extended_to_exception

end H013Separator
