import CostRecurrence
import PrimitiveClockTwoSided

namespace BB6.Agent10.ChampionWindow
open BB6ChampionArithmetic
open BB6.Agent10.PrimitiveClock

private theorem pow_lower (b : Nat) (hb : 4≤b) : 2*b+3≤2^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : 4≤b
    · have h' := ih h
      rw [Nat.pow_succ]
      omega
    · have : b=3 := by omega
      subst b
      decide

private theorem next_growth (b : Nat) (hb : 63≤b) : 2*b+2≤nextRight b := by
  have h := pow_lower b (by omega)
  unfold nextRight
  omega

private theorem next_big (b : Nat) (hb : 63≤b) : 63≤nextRight b := by
  have h := next_growth b hb
  omega

private theorem v2_width (L n : Nat) (hn : n<2^L) : v2 n≤L := by
  induction L generalizing n with
  | zero =>
    have he : n=0 := by simp at hn; omega
    subst n
    rw [v2]; decide
  | succ L ih =>
    rw [v2]
    split
    · omega
    · split
      · have h : n/2<2^L := by rw [Nat.pow_succ] at hn; omega
        have := ih (n/2) h
        omega
      · omega

private theorem pow_square (b : Nat) : 4^b=2^b*2^b := by rw [← Nat.mul_pow]

private theorem overhead (b : Nat) (hb : 63≤b) : 42*2^b+49+12*b≤4^b := by
  have hp := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) (show 6≤b by omega)
  have hlin := pow_linear b
  rw [pow_square]
  generalize 2^b=p at *
  have hm := Nat.mul_le_mul_right p (show 64≤p by simpa using hp)
  omega

private theorem increment_upper (L n m a b : Nat) (hb : 63≤b) (ha : L+a≤b) (hn : n<2^L) :
    proposedIncrementCost (m%3) n a b≤7*4^b := by
  have hv := v2_width L n hn
  have h := overhead b hb
  unfold proposedIncrementCost
  omega

private theorem increment_sharp (L n m a b : Nat) (hb : 63≤b) (ha : L+a≤b) (hn : n<2^L) :
    2*proposedIncrementCost (m%3) n a b≤13*4^b := by
  have hp := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) (show 7≤b by omega)
  have hlin := pow_linear b
  have hv := v2_width L n hn
  unfold proposedIncrementCost
  rw [pow_square]
  generalize 2^b=p at *
  have hm := Nat.mul_le_mul_right p (show 128≤p by simpa using hp)
  omega

private theorem increment_lower (m n a b : Nat) : 6*4^b≤proposedIncrementCost m n a b := by
  have h := pow_linear b
  unfold proposedIncrementCost
  omega

private theorem reset_upper (L a b : Nat) (hb : 63≤b) (ha : L+a≤b) :
    resetCost L a b≤7*4^b := by
  have h := overhead b hb
  unfold resetCost
  omega

private theorem carry_budget (b : Nat) (hb : 63≤b) : 8*4^b≤4^(nextRight b) := by
  have hg := next_growth b hb
  have hm := Nat.pow_le_pow_right (n:=4) (by decide : 0<4) (show b+2≤nextRight b by omega)
  rw [Nat.pow_add] at hm
  omega

private theorem exponent_budget (L m a b : Nat) (hb : 63≤b) (ha : L+a≤b) :
    L+nextExponent m a b≤nextRight b := by
  have h := next_growth b hb
  unfold nextExponent
  split <;> omega

private theorem reset_index_good (L a : Nat) : 0<resetIndex L a ∧ resetIndex L a<2^(L+a+2) := by
  have hl := Nat.one_le_pow L 2 (by decide)
  have ha := Nat.one_le_pow a 2 (by decide)
  constructor
  · unfold resetIndex
    have h := Nat.mul_le_mul (show 3≤4*2^L-1 by omega) ha
    omega
  · rw [resetIndex_eq_pow_sub]
    have h := Nat.one_le_pow (L+a+2) 2 (by decide)
    omega

/-- The entire spent clock and tape parameters fit under the next right counter. -/
theorem section_budget (n L m a b acc : Nat) (hb : 63≤b) (ha : L+a≤b)
    (hc : acc≤4^b) (hn : n<2^L) :
    let f := sectionResult n m a b
    63≤f.right ∧ L+f.exponent≤f.right ∧ acc+f.cost≤4^f.right := by
  induction n generalizing L m a b acc with
  | zero => simpa [sectionResult] using And.intro hb (And.intro ha hc)
  | succ n ih =>
    have hcost := increment_upper L (n+1) m a b hb ha hn
    have hacc : acc+proposedIncrementCost (m%3) (n+1) a b≤4^(nextRight b) := by
      have := carry_budget b hb
      omega
    have h := ih L (nextMarker m) (nextExponent m a b) (nextRight b)
      (acc+proposedIncrementCost (m%3) (n+1) a b) (next_big b hb)
      (exponent_budget L m a b hb ha) hacc (by omega)
    simpa only [sectionResult, Nat.add_assoc] using h

def rightAfter : Nat → Nat → Nat
  | 0,b => b
  | n+1,b => rightAfter n (nextRight b)

private theorem rightAfter_shift (n b : Nat) : rightAfter n (nextRight b)=nextRight (rightAfter n b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih (nextRight b)

private theorem rightAfter_big (n b : Nat) (hb : 63≤b) : 63≤rightAfter n b := by
  induction n generalizing b with
  | zero => exact hb
  | succ n ih => exact ih _ (next_big b hb)

/-- Last positive countdown stage dominates all preceding work, including any
    initial accumulator satisfying the invariant. -/
theorem section_final_window (n L m a b acc : Nat) (hb : 63≤b) (ha : L+a≤b)
    (hc : acc≤4^b) (hn : n+1<2^L) :
    let B := rightAfter n b
    let f := sectionResult (n+1) m a b
    63≤B ∧ 6*4^B≤acc+f.cost ∧ 2*(acc+f.cost)≤15*4^B ∧
      f.right=nextRight B ∧ L+f.exponent≤f.right := by
  induction n generalizing L m a b acc with
  | zero =>
    have hu := increment_sharp L 1 m a b hb ha hn
    have hl := increment_lower (m%3) 1 a b
    have he := exponent_budget L m a b hb ha
    simp only [rightAfter, sectionResult, Nat.add_zero, Nat.zero_add]
    exact ⟨hb,by omega,by omega,trivial,he⟩
  | succ n ih =>
    have hcost := increment_upper L (n+1+1) m a b hb ha hn
    have hacc : acc+proposedIncrementCost (m%3) (n+1+1) a b≤4^(nextRight b) := by
      have := carry_budget b hb
      omega
    have h := ih L (nextMarker m) (nextExponent m a b) (nextRight b)
      (acc+proposedIncrementCost (m%3) (n+1+1) a b) (next_big b hb)
      (exponent_budget L m a b hb ha) hacc (by omega)
    -- Unfold exactly the outer recursion, leaving the huge remaining section symbolic.
    change 63≤rightAfter n (nextRight b) ∧ _ at h
    simpa only [rightAfter, sectionResult.eq_2, Nat.add_assoc] using h

private theorem terminal_small (L a B : Nat) (hb : 63≤B) (ha : L+a≤nextRight B) :
    2*terminalCost L a≤4^B := by
  have hp := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) (show 6≤B by omega)
  unfold terminalCost nextRight at *
  rw [pow_square]
  generalize 2^B=p at *
  have hm := Nat.mul_le_mul_right p (show 64≤p by simpa using hp)
  omega

private theorem after_reset (L a b acc : Nat) (hb : 63≤b) (ha : L+a≤b) (hc : acc≤4^b) :
    63≤nextRight b ∧ (L+a+2)+b≤nextRight b ∧
      acc+resetCost L a b≤4^(nextRight b) ∧
      0<resetIndex L a ∧ resetIndex L a<2^(L+a+2) := by
  have hg := next_growth b hb
  have hu := reset_upper L a b hb ha
  have hc' := carry_budget b hb
  exact ⟨next_big b hb,by omega,by omega,reset_index_good L a⟩

-- Keep the initial values symbolic: no giant natural is ever evaluated.
def fullScore (root L n a b : Nat) : Nat :=
  let f := sectionResult n 2 a b
  let L1 := L+f.exponent+2
  let N1 := resetIndex L f.exponent
  let g := sectionResult N1 2 f.right (nextRight f.right)
  let L2 := L1+g.exponent+2
  let N2 := resetIndex L1 g.exponent
  let j := sectionResult N2 2 g.right (nextRight g.right)
  root+f.cost+resetCost L f.exponent f.right+g.cost+
    resetCost L1 g.exponent g.right+j.cost+terminalCost L2 j.exponent

def penultimateRight (L n a b : Nat) : Nat :=
  let f := sectionResult n 2 a b
  let L1 := L+f.exponent+2
  let N1 := resetIndex L f.exponent
  let g := sectionResult N1 2 f.right (nextRight f.right)
  let N2 := resetIndex L1 g.exponent
  rightAfter (N2-1) g.right

theorem full_window (root L n a b : Nat) (hb : 63≤b) (ha : L+a≤b)
    (hc : root≤4^b) (hn : n<2^L) :
    let A := penultimateRight L n a b
    let B := nextRight A
    63≤A ∧ 6*4^B≤fullScore root L n a b ∧ fullScore root L n a b≤8*4^B := by
  let f := sectionResult n 2 a b
  let L1 := L+f.exponent+2
  let N1 := resetIndex L f.exponent
  let g := sectionResult N1 2 f.right (nextRight f.right)
  let L2 := L1+g.exponent+2
  let N2 := resetIndex L1 g.exponent
  let acc1 := root+f.cost+resetCost L f.exponent f.right
  let acc2 := acc1+g.cost+resetCost L1 g.exponent g.right
  have h1 := section_budget n L 2 a b root hb ha hc hn
  obtain ⟨hf,hef,hcf⟩ := h1
  obtain ⟨hb1,ha1,hc1,_,hn1⟩ := after_reset L f.exponent f.right (root+f.cost) hf hef hcf
  have h2 := section_budget N1 L1 2 f.right (nextRight f.right) acc1 hb1 ha1 hc1 hn1
  obtain ⟨hg,heg,hcg⟩ := h2
  obtain ⟨hb2,ha2,hc2,hpos2,hn2⟩ := after_reset L1 g.exponent g.right (acc1+g.cost) hg heg hcg
  let r := N2-1
  have hr : r+1=N2 := by dsimp [r]; omega
  have h3 := section_final_window r L2 2 g.right (nextRight g.right) acc2 hb2 ha2 hc2 (by rw [hr]; exact hn2)
  let A := penultimateRight L n a b
  let B := nextRight A
  have hshift : rightAfter r (nextRight g.right)=B := rightAfter_shift r g.right
  change 63≤rightAfter r (nextRight g.right) ∧ _ at h3
  rw [hr,hshift] at h3
  obtain ⟨_,hlo,hhi,hout,hpar⟩ := h3
  have ht := terminal_small L2 (sectionResult N2 2 g.right (nextRight g.right)).exponent B
    (next_big A (rightAfter_big r g.right hg)) (by rw [← hout]; exact hpar)
  change 63≤A ∧ 6*4^B≤acc2+(sectionResult N2 2 g.right (nextRight g.right)).cost+terminalCost L2 (sectionResult N2 2 g.right (nextRight g.right)).exponent ∧ _
  refine ⟨rightAfter_big r g.right hg,by omega,?_⟩
  change acc2+(sectionResult N2 2 g.right (nextRight g.right)).cost+terminalCost L2 (sectionResult N2 2 g.right (nextRight g.right)).exponent≤8*4^B
  omega

end BB6.Agent10.ChampionWindow

namespace BB6.Agent10.ChampionWindow
open BB6ChampionArithmetic BB6.Agent10.PrimitiveClock BB6Coverage

theorem safe_window (A : Nat) (ha : 63≤A) :
    scoreEnvelope (nextRight A-(A+4)/2)≤6*4^(nextRight A) := by
  let d := (A+4)/2
  let B := nextRight A
  let K := B-d
  have hb : 2*A+2≤B := next_growth A ha
  have hd : 5≤d := by dsimp [d]; omega
  have hK : K+d=B := by dsimp [K,d] at *; omega
  have hgap : A+3≤2*d := by dsimp [d]; omega
  have hp := Nat.pow_le_pow_right (n:=2) (by decide : 0<2) hgap
  have hp' : 8*2^A≤4^d := by
    rw [show 4^d=2^(2*d) by rw [Nat.pow_mul]]
    rw [Nat.pow_add] at hp
    omega
  have hcoef : 48*(K+6)≤6*4^d := by
    have hb' : B=2^A-1 := rfl
    omega
  change 48*(K+6)*4^K≤6*4^B
  rw [← hK,Nat.pow_add]
  calc
    _≤(6*4^d)*4^K := Nat.mul_le_mul_right _ hcoef
    _=6*(4^K*4^d) := by rw [Nat.mul_assoc, Nat.mul_comm (4^d) (4^K)]

/-- The arithmetic comparison does not require materializing any enormous integer. -/
theorem window_fatal_safe {A B C n : Nat} (ha : 63≤A) (hb : B=nextRight A)
    (hc : 6*4^B≤C) (hx : LateFatalExcluded (B-(A+4)/2)) (hh : HaltsAfter machine n) : n+2≤C := by
  subst B
  exact literal_score_bound hx (Nat.le_trans (safe_window A ha) hc) n hh

theorem window_fatal_beats {B C H N : Nat} (hc : C≤8*4^B)
    (hr : Reach 2 H) (hb : Band H N) (hf : Fatal H N) (hl : B≤N) :
    ∃ n, HaltsAfter machine n ∧ C<n+1 := by
  have hp := Nat.one_le_pow B 4 (by decide)
  exact late_fatal_exceeds hr hb hf hl (by omega)

#print axioms section_budget
#print axioms section_final_window
#print axioms full_window
#print axioms safe_window
#print axioms window_fatal_safe
#print axioms window_fatal_beats
end BB6.Agent10.ChampionWindow
