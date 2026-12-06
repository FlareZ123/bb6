import Agent10Raw133Join6V17
import F22P110CycleProof

namespace BB6.Agent10Raw133Join6V18
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def coarse := Agent10Raw133Join6V17.coarse
def solved := Agent10F22P110Macro.parent

theorem fine_exact : Agent10Raw133Join6V17.fine.all
    (fun p => tableOK p solved) = true := by decide +kernel

theorem fine_reverse : Agent10Raw133Join6V17.fine.any
    (fun p => tableOK p solved) = true := by decide +kernel

theorem fine_discharge :
    ∀ p ∈ Agent10Raw133Join6V17.fine, Cover (WeightedBound 1000000) p := by
  intro p hp
  have he := List.all_eq_true.mp fine_exact p hp
  rw [tableOK_sound _ _ he]
  exact Agent10F22P110Cycle.cover _

theorem f22_cover : Cover (WeightedBound 1000000) Agent10Raw133F22.parent :=
  Agent10Raw133Join6V17.f22_cover_of_remaining fine_discharge

theorem six_hole_cover_of_remaining
    (hc : ∀ t ∈ coarse, Cover (WeightedBound (2^280)) t) :
    Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent :=
  Agent10Raw133Join6V17.six_hole_cover_of_remaining hc fine_discharge

theorem coarse_count : coarse.length = 7 := by decide +kernel
theorem cylinder_mass_sum : Agent10Raw133Join6V12.cylinderMass coarse = 68359375 := by decide +kernel

#print axioms fine_exact
#print axioms fine_reverse
#print axioms fine_discharge
#print axioms f22_cover
#print axioms six_hole_cover_of_remaining
#print axioms coarse_count
#print axioms cylinder_mass_sum
end BB6.Agent10Raw133Join6V18
