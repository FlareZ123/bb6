import Agent10Raw133Join6V20Three
import Agent10Raw133F15Closed
import Agent10Raw133F17AfterFourDigit
namespace BB6.Agent10Raw133Join6V20Fine
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
def remaining := Agent10Raw133F17AfterFourDigit.remaining
def coarse : List PartialMachine := [Agent10Raw133F15.parent, Agent10Raw133F17.parent]
theorem exact_forward : Agent10Raw133Join6V20Three.coarse.all
    (fun p => coarse.any (fun t => tableOK p t)) = true := by decide +kernel
theorem exact_reverse : coarse.all
    (fun p => Agent10Raw133Join6V20Three.coarse.any (fun t => tableOK p t)) = true := by decide +kernel
theorem six_hole_cover_of_remaining
    (hc : ∀ t ∈ remaining, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent := by
  apply Agent10Raw133Join6V20Three.six_hole_cover_of_remaining
  intro p hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp exact_forward p hp)
  rw [tableOK_sound _ _ he]
  simp only [coarse,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h <;> subst t
  · exact Agent10Raw133Join6V12.bound_mono _ _ _ (by decide +kernel) Agent10Raw133F15Closed.cover
  · exact Agent10Raw133Join6V12.bound_mono _ _ _ (by decide +kernel) (Agent10Raw133F17AfterFourDigit.cover_of_remaining hc)
theorem remaining_count : remaining.length = 6 := by decide +kernel
theorem remaining_holes : remaining.all (fun p => Agent10Raw133Join6V12.holeCount p == 1) = true := by decide +kernel
theorem cylinder_mass_sum : Agent10Raw133Join6V12.cylinderMass remaining = 150 := by decide +kernel
#print axioms exact_forward
#print axioms exact_reverse
#print axioms six_hole_cover_of_remaining
#print axioms remaining_count
#print axioms remaining_holes
#print axioms cylinder_mass_sum
end BB6.Agent10Raw133Join6V20Fine
