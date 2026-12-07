import Agent10Raw133Join6V19
import Agent10Raw133F09Closed

namespace BB6.Agent10Raw133Join6V20
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def coarse := Agent10Raw133Join6V19.coarse.drop 1

theorem f09_identity :
    Agent10Raw133Join6V11.child ⟨false,true,3⟩ = Agent10Raw133F09.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem split_exact : Agent10Raw133Join6V19.coarse = Agent10Raw133F09.parent :: coarse := by
  rw [← f09_identity]
  rfl

theorem six_hole_cover_of_remaining
    (hc : ∀ t ∈ coarse, Cover (WeightedBound (2^280)) t) :
    Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent := by
  apply Agent10Raw133Join6V19.six_hole_cover_of_remaining
  intro t ht
  rw [split_exact] at ht
  rcases List.mem_cons.mp ht with h | h
  · subst t
    exact Agent10Raw133Join6V12.bound_mono _ _ _ (by decide +kernel)
      Agent10Raw133F09Closed.cover
  · exact hc t h

theorem coarse_count : coarse.length = 5 := by decide +kernel
theorem coarse_holes : coarse.all (fun p => Agent10Raw133Join6V12.holeCount p == 5) = true := by decide +kernel
theorem cylinder_mass_sum : Agent10Raw133Join6V12.cylinderMass coarse = 48828125 := by decide +kernel

#print axioms f09_identity
#print axioms split_exact
#print axioms six_hole_cover_of_remaining
#print axioms coarse_count
#print axioms coarse_holes
#print axioms cylinder_mass_sum
end BB6.Agent10Raw133Join6V20
