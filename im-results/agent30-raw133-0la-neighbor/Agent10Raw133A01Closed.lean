import Agent10Raw133A01
import A01GapProof
namespace BB6.Agent10Raw133A01Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def solved : List PartialMachine := [Agent10A01Gap.parent .p96, Agent10A01Gap.parent .p97]
theorem fine_exact : Agent10Raw133A01.remainingTables.all
    (fun p => solved.any (fun t => tableOK p t)) = true := by decide +kernel
theorem fine_reverse : solved.all
    (fun p => Agent10Raw133A01.remainingTables.any (fun t => tableOK p t)) = true := by decide +kernel
theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h <;> subst t
  · exact Agent10A01Gap.cover .p96 _
  · exact Agent10A01Gap.cover .p97 _
theorem cover : Cover (WeightedBound 1000000) Agent10Raw133A01.parent := by
  apply Agent10Raw133A01.cover_of_remaining
  intro p hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp fine_exact p hp)
  rw [tableOK_sound _ _ he]
  exact solved_cover t ht
#print axioms fine_exact
#print axioms fine_reverse
#print axioms solved_cover
#print axioms cover
end BB6.Agent10Raw133A01Closed
