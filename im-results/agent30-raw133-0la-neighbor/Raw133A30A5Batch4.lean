import Raw133A30A5Branch21
import Agent10Raw133Growth

namespace BB6.Agent30Raw133A5X21
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Consume the new exact residual witnesses at their actual first-hole cut. -/
theorem child_cover (B : Nat) (hb : 1000000 ≤ B) : Cover (WeightedBound B) actualChild := by
  apply child_cover_of_residuals B hb
  intro t ht
  change t ∈ [BB6.Agent10Raw133Growth.table false, BB6.Agent10Raw133Growth.table true] at ht
  rcases List.mem_cons.mp ht with he | he
  · subst t
    exact BB6.Agent10Raw133Growth.cover false B
  · have he' : t = BB6.Agent10Raw133Growth.table true := by simpa using he
    subst t
    exact BB6.Agent10Raw133Growth.cover true B
#print axioms child_cover
end BB6.Agent30Raw133A5X21
