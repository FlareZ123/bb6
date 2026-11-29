import Raw34D1RDLive10
import Raw34D1RDC1LB

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23Raw34D1RDLive9
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
open BB6.Agent23Raw34D1RDLive10

/--
The D1=1RD parent now needs only the nine remaining live C1 branches:
the C1=0RB Cover is already consumed by Live10, and the C1=1LB Cover is
supplied by the complete six-hole child theorem.
-/
theorem cover_from_live9 (B : Nat) (hB : 2000 ≤ B)
    (h : ∀ a, a ∈ liveCodes → a ≠ 15 →
      Cover (WeightedBound B) (child a)) :
    Cover (WeightedBound B) parent := by
  apply BB6.Agent23Raw34D1RDLive10.cover_from_live B (Nat.le_trans (by decide : 431 ≤ 2000) hB)
  intro a ha
  by_cases h15 : a = 15
  · subst a
    exact lift hB BB6.Agent23Raw34D1RDC1LB.cover
  · exact h a ha h15

#print axioms cover_from_live9
end BB6.Agent23Raw34D1RDLive9
