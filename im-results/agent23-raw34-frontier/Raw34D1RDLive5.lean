import Raw34D1RDLive6
import Raw34D1RDC1ZeroRE

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23Raw34D1RDLive5
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
open BB6.Agent23Raw34D1RDLive10

def remaining : List Nat := [6,14,18,20,24]
theorem live_count : remaining.length = 5 := by decide
theorem cover_from_live5 (B : Nat) (hB : 2000 ≤ B)
    (h : ∀ a ∈ remaining, Cover (WeightedBound B) (child a)) :
    Cover (WeightedBound B) parent := by
  apply BB6.Agent23Raw34D1RDLive6.cover_from_live6 B hB
  intro a ha
  by_cases h12 : a = 12
  · subst a
    exact lift (Nat.le_trans (by decide : 400 ≤ 2000) hB) BB6.Agent23Raw34D1RDC1ZeroRE.cover
  · apply h a
    simp [BB6.Agent23Raw34D1RDLive6.remaining, remaining] at ha ⊢
    omega

#print axioms cover_from_live5
end BB6.Agent23Raw34D1RDLive5
