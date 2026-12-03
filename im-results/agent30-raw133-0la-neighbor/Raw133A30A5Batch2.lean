import Raw133A30A5Branch08
import XorRaw13308A
import XorRaw13308B

namespace BB6.Agent30Raw133A5X08
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Consume the new exact residual witnesses at their actual first-hole cut. -/
theorem child_cover (B : Nat) (hb : 1000000 ≤ B) : Cover (WeightedBound B) actualChild := by
  apply child_cover_of_residuals B hb
  intro t ht
  change t ∈ [BB6.Agent10XorRaw13308A.table, BB6.Agent10XorRaw13308B.table] at ht
  rcases List.mem_cons.mp ht with he | he
  · subst t
    exact BB6.Agent10XorRaw13308A.cover B
  · have he' : t = BB6.Agent10XorRaw13308B.table := by simpa using he
    subst t
    exact BB6.Agent10XorRaw13308B.cover B
#print axioms child_cover
end BB6.Agent30Raw133A5X08
