import F17PushdownR0
import F17PushdownR5
import HardRootChecks

namespace BB6.Agent30F17Pushdown
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cover0 (B : Nat) : Cover (WeightedBound B) Agent30F17PushdownR0.table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (Agent30F17PushdownR0.never m hm)

theorem cover5 (B : Nat) : Cover (WeightedBound B) Agent30F17PushdownR5.table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (Agent30F17PushdownR5.never m hm)

#print axioms cover0
#print axioms cover5
end BB6.Agent30F17Pushdown
