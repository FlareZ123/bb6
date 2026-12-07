import Agent10Raw133F20
import F20AlternatingGrowthProof

namespace BB6.Agent10Raw133F20Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def solved : List PartialMachine := [Agent10F20Growth.parent]

theorem fine_exact : Agent10Raw133F20.remainingTables.all
    (fun p => solved.any (fun t => tableOK p t)) = true := by decide +kernel

theorem fine_reverse : solved.all
    (fun p => Agent10Raw133F20.remainingTables.any (fun t => tableOK p t)) = true := by decide +kernel

theorem fine_discharge : ∀ p ∈ Agent10Raw133F20.remainingTables, Cover (WeightedBound 1000000) p := by
  intro p hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp fine_exact p hp)
  rw [tableOK_sound _ _ he]
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  subst t
  exact Agent10F20Growth.cover _

theorem cover : Cover (WeightedBound 1000000) Agent10Raw133F20.parent :=
  Agent10Raw133F20.cover_of_remaining fine_discharge

#print axioms fine_exact
#print axioms fine_reverse
#print axioms fine_discharge
#print axioms cover
end BB6.Agent10Raw133F20Closed
