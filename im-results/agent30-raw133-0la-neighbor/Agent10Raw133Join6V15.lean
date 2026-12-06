import Agent10Raw133Join6V14
import F22P66WordMachines

namespace BB6.Agent10Raw133Join6V15
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def coarse := Agent10Raw133Join6V14.coarse
def fine := (Agent10Raw133Join6V14.fine.drop 1).take 1 ++ Agent10Raw133Join6V14.fine.drop 3
def solved : List PartialMachine := [Agent10F22WordMachines.parent false, Agent10F22WordMachines.parent true]

theorem fine_exact : Agent10Raw133Join6V14.fine.all
    (fun p => (solved ++ fine).any (fun t => tableOK p t)) = true := by decide +kernel

theorem fine_reverse : (solved ++ fine).all
    (fun p => Agent10Raw133Join6V14.fine.any (fun t => tableOK p t)) = true := by decide +kernel

theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h | h
  · subst t
    exact Agent10F22WordMachines.cover false _
  · subst t
    exact Agent10F22WordMachines.cover true _

theorem fine_discharge
    (hf : ∀ t ∈ fine, Cover (WeightedBound 1000000) t) :
    ∀ p ∈ Agent10Raw133Join6V14.fine, Cover (WeightedBound 1000000) p := by
  intro p hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp fine_exact p hp)
  rw [tableOK_sound _ _ he]
  rcases List.mem_append.mp ht with h | h
  · exact solved_cover t h
  · exact hf t h

theorem f22_cover_of_remaining
    (hf : ∀ t ∈ fine, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound 1000000) Agent10Raw133F22.parent :=
  Agent10Raw133Join6V14.f22_cover_of_remaining (fine_discharge hf)

theorem six_hole_cover_of_remaining
    (hc : ∀ t ∈ coarse, Cover (WeightedBound (2^280)) t)
    (hf : ∀ t ∈ fine, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent :=
  Agent10Raw133Join6V14.six_hole_cover_of_remaining hc (fine_discharge hf)

theorem coarse_count : coarse.length = 7 := by decide +kernel
theorem fine_count : fine.length = 4 := by decide +kernel
theorem fine_holes : fine.all (fun p => Agent10Raw133Join6V12.holeCount p == 1) = true := by decide +kernel
theorem cylinder_mass_sum : Agent10Raw133Join6V12.cylinderMass coarse + Agent10Raw133Join6V12.cylinderMass fine = 68359475 := by decide +kernel

#print axioms fine_exact
#print axioms fine_reverse
#print axioms solved_cover
#print axioms fine_discharge
#print axioms f22_cover_of_remaining
#print axioms six_hole_cover_of_remaining
#print axioms coarse_count
#print axioms fine_count
#print axioms fine_holes
#print axioms cylinder_mass_sum
end BB6.Agent10Raw133Join6V15
