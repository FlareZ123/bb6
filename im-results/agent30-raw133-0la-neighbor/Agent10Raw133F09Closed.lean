import Agent10Raw133F09
import F09DoubleCounter

namespace BB6.Agent10Raw133F09Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def solved : List PartialMachine := [
  Agent10F09Counter.parent .p16, Agent10F09Counter.parent .p17, Agent10F09Counter.parent .p18,
  Agent10F09DoubleCounter.parent .p193, Agent10F09DoubleCounter.parent .p194, Agent10F09DoubleCounter.parent .p255]

theorem fine_exact : Agent10Raw133F09.remainingTables.all
    (fun p => solved.any (fun t => tableOK p t)) = true := by decide +kernel

theorem fine_reverse : solved.all
    (fun p => Agent10Raw133F09.remainingTables.any (fun t => tableOK p t)) = true := by decide +kernel

theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h | h | h | h | h | h
  · subst t
    exact Agent10F09Counter.cover .p16 _
  · subst t
    exact Agent10F09Counter.cover .p17 _
  · subst t
    exact Agent10F09Counter.cover .p18 _
  · subst t
    exact Agent10F09DoubleCounter.cover .p193 _
  · subst t
    exact Agent10F09DoubleCounter.cover .p194 _
  · subst t
    exact Agent10F09DoubleCounter.cover .p255 _

theorem fine_discharge : ∀ p ∈ Agent10Raw133F09.remainingTables, Cover (WeightedBound 1000000) p := by
  intro p hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp fine_exact p hp)
  rw [tableOK_sound _ _ he]
  exact solved_cover t ht

theorem cover : Cover (WeightedBound 1000000) Agent10Raw133F09.parent :=
  Agent10Raw133F09.cover_of_remaining fine_discharge

#print axioms fine_exact
#print axioms fine_reverse
#print axioms solved_cover
#print axioms fine_discharge
#print axioms cover
end BB6.Agent10Raw133F09Closed
