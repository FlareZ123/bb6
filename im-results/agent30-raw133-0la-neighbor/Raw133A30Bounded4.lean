import Raw133A30Bounded
import Raw133A30Ancestor4

namespace BB6.Agent30Raw133Join4
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Literal equality at the actual receiving cut, not an identifier match. -/
theorem target_eq : BB6.Agent30Raw133A4.targetTable = BB6.Agent30Raw133Neighbor.parent :=
  BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)

theorem four_hole_cover : Cover (WeightedBound (2^280)) BB6.Agent30Raw133A4.parent := by
  apply BB6.Agent30Raw133A4.parent_cover_of_child _ (by decide +kernel)
  rw [target_eq]
  exact BB6.Agent30Raw133Join.three_hole_cover

#print axioms target_eq
#print axioms four_hole_cover
end BB6.Agent30Raw133Join4
