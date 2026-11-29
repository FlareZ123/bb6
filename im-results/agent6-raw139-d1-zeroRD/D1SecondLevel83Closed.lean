import D1SecondLevel83Factored
import D1EightAll
import D1D9Parent
import D6C0Parent
import D6C4Parent
import D6C6Parent
import D6C9Parent
import D6C16Parent

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent6D1SecondLevel83Closed
open BB6Coverage BB6.Agent13BlankDelay

/-- The seven side conditions of the 83-frontier theorem are supplied by
source-gated child and parent Covers. Only the 83 residual partial machines
remain as hypotheses. -/
theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h : ∀ p ∈ BB6.Agent6D1SecondLevel83Factored.frontier,
      Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p := by
  have h9 : Cover (WeightedBound 3000) BB6.Agent6D1NineReduce.p := by
    have heq : BB6.Agent6D1NineReduce.p =
        FAR.fromCodes [7,24,11,24,14,24,9,13,24,24,24,24] := by
      funext ⟨q,b⟩
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide
    rw [heq]
    exact BB6.Agent6D1D9.cover
  exact BB6.Agent6D1SecondLevel83Factored.cover_of_frontier B hB
    BB6.Agent6D1EightAll.cover h9
    D6C0.cover D6C4.cover D6C6.cover D6C9.cover D6C16.cover h

#print axioms cover_of_frontier
end BB6.Agent6D1SecondLevel83Closed
