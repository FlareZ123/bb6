import Raw46RootAfter1LB0RB
import Raw46_0Ra

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent12Raw46

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- The source-accepted C1=0RA child is definitionally the exact Raw46 root child. -/
theorem child0RA_eq :
    child ⟨false,true,0⟩ = BB6.Agent1Raw46_0Ra.parent := by
  rfl

/-- Discharge C1=0RA at bound 7014 using its complete source-accepted Cover. -/
theorem child0RA_weighted :
    ∀ m, compatible (child ⟨false,true,0⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent1Raw46_0Ra.parent m := by
    simpa [child0RA_eq] using hm
  exact BB6.Agent1Raw46_0Ra.parent_cover.sound m hm'

/-- Remove the now-certified C1=0RA child from the eight-child frontier. -/
def unresolvedAfter1LB0RB0RA : List Move :=
  unresolvedAfter1LB0RB.filter (fun mv => decide (mv ≠ ⟨false,true,0⟩))

theorem unresolvedAfter1LB0RB0RA_length :
    unresolvedAfter1LB0RB0RA.length = 7 := by
  decide

theorem unresolvedAfter1LB0RB0RA_mem {mv : Move}
    (hm : mv ∈ unresolvedAfter1LB0RB)
    (hne : mv ≠ ⟨false,true,0⟩) :
    mv ∈ unresolvedAfter1LB0RB0RA := by
  simpa [unresolvedAfter1LB0RB0RA, hne] using hm

/-- Raw46's root bound now has seven, rather than eight, residual C1 Covers. -/
theorem weighted_of_seven
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RA,
      ∀ m, compatible (child mv) m → WeightedBound 7014 m) :
    ∀ m, compatible parent m → WeightedBound 7014 m := by
  apply weighted_of_eight
  intro mv hmv m hm
  by_cases h0 : mv = ⟨false,true,0⟩
  · subst mv
    exact child0RA_weighted m hm
  · exact h mv (unresolvedAfter1LB0RB0RA_mem hmv h0) m hm

theorem cover_of_seven
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RA,
      Cover (WeightedBound 7014) (child mv)) :
    Cover (WeightedBound 7014) parent :=
  .leaf parent (weighted_of_seven (fun mv hm => (h mv hm).sound))

#check parent_table_after1LB0RB
#check unresolvedAfter1LB0RB_length
#check child1LB_eq
#check child0RB_eq
#check c1RB_parent_table
#check child0RA_eq
#check child0RA_weighted
#check unresolvedAfter1LB0RB0RA_length
#check weighted_of_seven
#check cover_of_seven
#check BB6.Agent12Raw46OneLB.parent_table
#check BB6.Agent12Raw46OneLB.all_completions
#check BB6.Agent12Raw46OneLB.cover
#check BB6.Agent10Raw46C1RB.all_completions
#check BB6.Agent10Raw46C1RB.cover
#check BB6.Agent1Raw46_0Ra.parent_table
#check BB6.Agent1Raw46_0Ra.parent_root
#check BB6.Agent1Raw46_0Ra.parent_nohalt
#check BB6.Agent1Raw46_0Ra.parent_support
#check BB6.Agent1Raw46_0Ra.parent_query
#check BB6.Agent1Raw46_0Ra.frontier_count
#check BB6.Agent1Raw46_0Ra.frontier_mass
#check BB6.Agent1Raw46_0Ra.parent_cover

#print axioms parent_table_after1LB0RB
#print axioms unresolvedAfter1LB0RB_length
#print axioms child1LB_eq
#print axioms child0RB_eq
#print axioms c1RB_parent_table
#print axioms child0RA_eq
#print axioms child0RA_weighted
#print axioms unresolvedAfter1LB0RB0RA_length
#print axioms weighted_of_seven
#print axioms cover_of_seven
#print axioms BB6.Agent12Raw46OneLB.parent_table
#print axioms BB6.Agent12Raw46OneLB.all_completions
#print axioms BB6.Agent12Raw46OneLB.cover
#print axioms BB6.Agent10Raw46C1RB.all_completions
#print axioms BB6.Agent10Raw46C1RB.cover
#print axioms BB6.Agent1Raw46_0Ra.parent_table
#print axioms BB6.Agent1Raw46_0Ra.parent_root
#print axioms BB6.Agent1Raw46_0Ra.parent_nohalt
#print axioms BB6.Agent1Raw46_0Ra.parent_support
#print axioms BB6.Agent1Raw46_0Ra.parent_query
#print axioms BB6.Agent1Raw46_0Ra.frontier_count
#print axioms BB6.Agent1Raw46_0Ra.frontier_mass
#print axioms BB6.Agent1Raw46_0Ra.parent_cover

end BB6.Agent12Raw46
