import Raw133A30A5Branch10
import XorRaw13310

namespace BB6.Agent30Raw133A5X10
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Consume the new exact residual witnesses at their actual first-hole cut. -/
theorem child_cover (B : Nat) (hb : 1000000 ≤ B) : Cover (WeightedBound B) actualChild := by
  apply child_cover_of_residuals B hb
  intro t ht
  change t ∈ [BB6.Agent10XorRaw13310.table] at ht
  have he : t = BB6.Agent10XorRaw13310.table := by simpa using ht
  subst t
  exact BB6.Agent10XorRaw13310.cover B
#print axioms child_cover
end BB6.Agent30Raw133A5X10
