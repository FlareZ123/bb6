import Agent46CanonicalCut
import Raw132LDLB4929

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 1LB/4929: 1RB1LE1RC0LB0RD1RF0RE---1LD1LB1LA1RC -/
theorem eq_4929 : BB6.Agent20Raw132LDLB4929.table = FAR.fromCodes [7,18,11,4,13,23,17,24,14,6,2,11] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem cover_4929 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,18,11,4,13,23,17,24,14,6,2,11]) := by
  apply Cover.leaf
  intro m hm
  have h : compatible (BB6.Agent20Raw132LDLB4929.table) m := by rw [eq_4929]; exact hm
  exact weighted_of_never B m (BB6.Agent20Raw132LDLB4929.never m h)
#print axioms cover_4929

end BB6.Agent2Raw132LDLiteralBank
