import Agent10Raw133Join6V12
import F22Hard5
import F22Hard6

namespace BB6.Agent10Raw133Join6V13
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def coarse := Agent10Raw133Join6V12.coarse
def fine := Agent10Raw133Join6V12.fine.drop 2
def solved : List PartialMachine := [Agent10F22Hard5.parent, Agent10F22Hard6.parent]

theorem fine_exact : Agent10Raw133Join6V12.fine.all
    (fun p => (solved ++ fine).any (fun t => tableOK p t)) = true := by decide +kernel

theorem fine_reverse : (solved ++ fine).all
    (fun p => Agent10Raw133Join6V12.fine.any (fun t => tableOK p t)) = true := by decide +kernel

theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h | h
  · subst t
    exact Agent10F22Hard5.cover _
  · subst t
    exact Agent10F22Hard6.cover _

theorem f22_cover_of_remaining
    (hf : ∀ t ∈ fine, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound 1000000) Agent10Raw133F22.parent := by
  apply Agent10Raw133F22V2.cover_of_remaining
  intro p hp
  have hh : p ∈ Agent10Raw133Join6V12.fine := hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp fine_exact p hh)
  rw [tableOK_sound _ _ he]
  rcases List.mem_append.mp ht with h | h
  · exact solved_cover t h
  · exact hf t h

theorem six_hole_cover_of_remaining
    (hc : ∀ t ∈ coarse, Cover (WeightedBound (2^280)) t)
    (hf : ∀ t ∈ fine, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent := by
  apply Agent10Raw133Join6V11.six_hole_cover_of_remaining
  intro t ht
  rw [Agent10Raw133Join6V12.split_exact] at ht
  rcases List.mem_append.mp ht with h | h
  · exact hc t h
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    subst t
    exact Agent10Raw133Join6V12.bound_mono _ _ _ (by decide +kernel) (f22_cover_of_remaining hf)

theorem coarse_count : coarse.length = 7 := by decide +kernel
theorem fine_count : fine.length = 7 := by decide +kernel
theorem fine_holes : fine.all (fun p => Agent10Raw133Join6V12.holeCount p == 1) = true := by decide +kernel
theorem cylinder_mass_sum : Agent10Raw133Join6V12.cylinderMass coarse + Agent10Raw133Join6V12.cylinderMass fine = 68359550 := by decide +kernel

#print axioms fine_exact
#print axioms fine_reverse
#print axioms solved_cover
#print axioms f22_cover_of_remaining
#print axioms six_hole_cover_of_remaining
#print axioms coarse_count
#print axioms fine_count
#print axioms fine_holes
#print axioms cylinder_mass_sum
end BB6.Agent10Raw133Join6V13
