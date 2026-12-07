import Agent10Raw133Join6V20
import F14Closed
import Agent10Raw133F16
import Agent10Raw133F20Closed
namespace BB6.Agent10Raw133Join6V20Three
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
def solved : List PartialMachine := [Agent10Raw133F14.parent, Agent10Raw133F16.parent, Agent10Raw133F20.parent]
def coarse : List PartialMachine := [Agent10Raw133Join6V11.child ⟨true,false,3⟩, Agent10Raw133Join6V11.child ⟨true,false,5⟩]
theorem exact_forward : Agent10Raw133Join6V20.coarse.all
    (fun p => (solved ++ coarse).any (fun t => tableOK p t)) = true := by decide +kernel
theorem exact_reverse : (solved ++ coarse).all
    (fun p => Agent10Raw133Join6V20.coarse.any (fun t => tableOK p t)) = true := by decide +kernel
theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h|h <;> subst t
  · exact Agent30Raw133F14Closed.cover
  · exact Agent10Raw133F16.cover
  · exact Agent10Raw133F20Closed.cover
theorem six_hole_cover_of_remaining
    (hc : ∀ t ∈ coarse, Cover (WeightedBound (2^280)) t) :
    Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent := by
  apply Agent10Raw133Join6V20.six_hole_cover_of_remaining
  intro p hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp exact_forward p hp)
  rw [tableOK_sound _ _ he]
  rcases List.mem_append.mp ht with h|h
  · exact Agent10Raw133Join6V12.bound_mono _ _ _ (by decide +kernel) (solved_cover t h)
  · exact hc t h
theorem coarse_count : coarse.length = 2 := by decide +kernel
theorem coarse_holes : coarse.all (fun p => Agent10Raw133Join6V12.holeCount p == 5) = true := by decide +kernel
theorem cylinder_mass_sum : Agent10Raw133Join6V12.cylinderMass coarse = 19531250 := by decide +kernel
#print axioms exact_forward
#print axioms exact_reverse
#print axioms solved_cover
#print axioms six_hole_cover_of_remaining
#print axioms coarse_count
#print axioms coarse_holes
#print axioms cylinder_mass_sum
end BB6.Agent10Raw133Join6V20Three
