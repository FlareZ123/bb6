import Agent30Raw133F01
import F01LastCorrelated

namespace BB6.Agent30Raw133F01
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0

theorem remaining_identity : remaining = BB6.Agent30Raw133F01Last.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem cover : Cover (WeightedBound 1000000) parent := by
  apply cover_of_remaining
  rw [remaining_identity]
  exact BB6.Agent30Raw133F01Last.cover _
#print axioms remaining_identity
#print axioms cover
end BB6.Agent30Raw133F01
