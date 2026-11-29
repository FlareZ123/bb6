import Raw34D1RDLive9
import Raw34D1RDC1RA

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23Raw34D1RDLive8
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
open BB6.Agent23Raw34D1RDLive10

def remaining : List Nat := [2,6,12,14,18,20,21,24]
theorem live_count : remaining.length = 8 := by decide
theorem cover_from_live8 (B : Nat) (hB : 2000 ≤ B)
    (h : ∀ a ∈ remaining, Cover (WeightedBound B) (child a)) :
    Cover (WeightedBound B) parent := by
  apply BB6.Agent23Raw34D1RDLive9.cover_from_live9 B hB
  intro a ha h15
  by_cases h8 : a = 8
  · subst a
    exact lift (Nat.le_trans (by decide : 431 ≤ 2000) hB) BB6.Agent23Raw34D1RDC1RA.cover
  · apply h a
    simp [liveCodes, remaining] at ha ⊢
    omega

#print axioms cover_from_live8
end BB6.Agent23Raw34D1RDLive8
