import F03OneGraft
import F03LastB1Invariant

namespace BB6.Agent30Raw133F03Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem exact_last :
    BB6.Agent30Raw133F03OneGraft.remainingTable = BB6.Agent30F03LastB1.parent := rfl

theorem cover : Cover (WeightedBound 1000000) BB6.Agent30Raw133F03.parent := by
  apply BB6.Agent30Raw133F03OneGraft.cover_of_remaining
  rw [exact_last]
  exact BB6.Agent30F03LastB1.cover 1000000

#print axioms exact_last
#print axioms cover
end BB6.Agent30Raw133F03Closed
