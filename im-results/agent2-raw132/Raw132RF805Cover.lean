import Agent46CanonicalCut
import Raw132RF805

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132RF805Cover

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- The exact 0RF/805 partial table in the FAR code convention. -/
theorem eq_805 :
    BB6.Agent2Raw132RF805.table =
      FAR.fromCodes [7,16,11,24,13,19,17,22,14,21,6,0] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

/-- The 0RF/805 cylinder is nonhalting for every compatible completion, so
    it is a weighted Cover at every bound. -/
theorem cover_805 (B : Nat) :
    Cover (WeightedBound B)
      (FAR.fromCodes [7,16,11,24,13,19,17,22,14,21,6,0]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible BB6.Agent2Raw132RF805.table m := by
    rw [eq_805]
    exact hm
  exact weighted_of_never B m (BB6.Agent2Raw132RF805.never m h)

#print axioms eq_805
#print axioms cover_805

end BB6.Agent2Raw132RF805Cover
