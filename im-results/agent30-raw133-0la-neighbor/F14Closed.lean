import Agent10Raw133F14
import F14TernaryGrowth

namespace BB6.Agent30Raw133F14Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem exact_last :
    Agent10Raw133F14.remainingTables.all
      (fun p => tableOK p Agent30F14Ternary.parent) = true := by decide +kernel

theorem fine_discharge :
    ∀ p ∈ Agent10Raw133F14.remainingTables, Cover (WeightedBound 1000000) p := by
  intro p hp
  have he := List.all_eq_true.mp exact_last p hp
  rw [tableOK_sound _ _ he]
  exact Agent30F14Ternary.cover _

theorem cover : Cover (WeightedBound 1000000) Agent10Raw133F14.parent :=
  Agent10Raw133F14.cover_of_remaining fine_discharge

#print axioms exact_last
#print axioms fine_discharge
#print axioms cover
end BB6.Agent30Raw133F14Closed
