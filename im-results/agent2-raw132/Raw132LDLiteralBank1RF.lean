import Agent46CanonicalCut
import Raw132LDRF2009

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 1RF/2009: 1RB0LA1RC1LA0RD1RD0RE---1LD1RF0LB1RA -/
theorem eq_2009 : BB6.Agent20Raw132LDRF2009.table = FAR.fromCodes [7,0,11,2,13,15,17,24,14,23,4,3] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_2009 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,2,13,15,17,24,14,23,4,3]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDRF2009.table) m := by rw [eq_2009]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDRF2009.never m h)
#print axioms cover_2009

end BB6.Agent2Raw132LDLiteralBank
