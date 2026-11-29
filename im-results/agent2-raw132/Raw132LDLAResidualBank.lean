import Agent46CanonicalCut
import Raw132LAPairExplicit
import Raw132LA2605

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLAResidualBank

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- Residual 2529 is the exact F0-hole cylinder from the frozen E0=1LD/E1=1LA
    roster. The table adapter is literal, not a relabeling or sampled trace. -/
theorem eq_2529 :
    BB6.Agent2Raw132LAPair.table false =
      FAR.fromCodes [7,0,11,18,13,21,17,0,14,2,24,13] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_2529 (B : Nat) :
    Cover (WeightedBound B)
      (FAR.fromCodes [7,0,11,18,13,21,17,0,14,2,24,13]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent2Raw132LAPair.table false) m := by
    rw [eq_2529]
    exact hm
  exact weighted_of_never B m
    (BB6.Agent2Raw132LAPairExact.never_explicit false m h)

#print axioms cover_2529

/-- Residual 2712 differs only in the fixed A1 transition. -/
theorem eq_2712 :
    BB6.Agent2Raw132LAPair.table true =
      FAR.fromCodes [7,12,11,18,13,21,17,0,14,2,24,13] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_2712 (B : Nat) :
    Cover (WeightedBound B)
      (FAR.fromCodes [7,12,11,18,13,21,17,0,14,2,24,13]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent2Raw132LAPair.table true) m := by
    rw [eq_2712]
    exact hm
  exact weighted_of_never B m
    (BB6.Agent2Raw132LAPairExact.never_explicit true m h)

#print axioms cover_2712

/-- Residual 2605 is the third one-hole cylinder in the same 1LA child. -/
theorem eq_2605 :
    BB6.Agent2Raw132LA2605.table =
      FAR.fromCodes [7,0,11,18,13,21,17,23,14,2,24,1] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_2605 (B : Nat) :
    Cover (WeightedBound B)
      (FAR.fromCodes [7,0,11,18,13,21,17,23,14,2,24,1]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible BB6.Agent2Raw132LA2605.table m := by
    rw [eq_2605]
    exact hm
  exact weighted_of_never B m
    (BB6.Agent2Raw132LA2605.never m h)

#print axioms cover_2605

/-- The three residuals are disjoint rows of the frozen discovery roster.
    This bank is only the residual subcover; it does not claim the whole
    7,755-open-leaf E1=1LA child Cover. -/
theorem residual_bank (B : Nat) :
    Cover (WeightedBound B)
      (FAR.fromCodes [7,0,11,18,13,21,17,0,14,2,24,13]) ∧
    Cover (WeightedBound B)
      (FAR.fromCodes [7,12,11,18,13,21,17,0,14,2,24,13]) ∧
    Cover (WeightedBound B)
      (FAR.fromCodes [7,0,11,18,13,21,17,23,14,2,24,1]) :=
  ⟨cover_2529 B, cover_2712 B, cover_2605 B⟩

#print axioms residual_bank

end BB6.Agent2Raw132LDLAResidualBank
