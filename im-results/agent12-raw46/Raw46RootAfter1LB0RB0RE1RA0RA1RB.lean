import Raw46RootAfter1LB0RB0RE1RA
import Raw46_0Ra
import Raw46_1Rb

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent12Raw46

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- The source-accepted C1=0RA child is definitionally the exact Raw46 root child. -/
theorem child0RA_eq :
    child ⟨false,true,0⟩ = BB6.Agent1Raw46_0Ra.parent := by
  rfl

/-- The source-accepted C1=1RB child is definitionally the exact Raw46 root child. -/
theorem child1RB_eq :
    child ⟨true,true,1⟩ = BB6.Agent1Raw46_1Rb.parent := by
  rfl

theorem child0RA_weighted :
    ∀ m, compatible (child ⟨false,true,0⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent1Raw46_0Ra.parent m := by
    simpa [child0RA_eq] using hm
  exact BB6.Agent1Raw46_0Ra.parent_cover.sound m hm'

theorem child1RB_weighted :
    ∀ m, compatible (child ⟨true,true,1⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent1Raw46_1Rb.parent m := by
    simpa [child1RB_eq] using hm
  exact BB6.Agent1Raw46_1Rb.parent_cover.sound m hm'

/-- Close the 0RA and 1RB children, retaining the exact 0RE/1RA residual frontiers. -/
def unresolvedAfter1LB0RB0RE1RA0RA1RB : List Move :=
  unresolvedAfter1LB0RB0RE1RA.filter (fun mv =>
    decide (mv ≠ ⟨false,true,0⟩ ∧ mv ≠ ⟨true,true,1⟩))

theorem unresolvedAfter1LB0RB0RE1RA0RA1RB_length :
    unresolvedAfter1LB0RB0RE1RA0RA1RB.length = 4 := by
  decide

theorem unresolvedAfter1LB0RB0RE1RA0RA1RB_mem {mv : Move}
    (hm : mv ∈ unresolvedAfter1LB0RB0RE1RA)
    (hne0ra : mv ≠ ⟨false,true,0⟩)
    (hne1rb : mv ≠ ⟨true,true,1⟩) :
    mv ∈ unresolvedAfter1LB0RB0RE1RA0RA1RB := by
  simpa [unresolvedAfter1LB0RB0RE1RA0RA1RB, hne0ra, hne1rb] using hm

/-- Raw46 now has four residual whole-child Covers plus the exact 0RE/1RA cut frontiers. -/
theorem weighted_of_four
    (h0re : ∀ e ∈ BB6.Agent1Raw46_0Re.frontier, Cover (WeightedBound 7014) e.2)
    (h1ra : ∀ e ∈ BB6.Agent1Raw46_1Ra.frontier, Cover (WeightedBound 7014) e.2)
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RE1RA0RA1RB,
      ∀ m, compatible (child mv) m → WeightedBound 7014 m) :
    ∀ m, compatible parent m → WeightedBound 7014 m := by
  apply weighted_of_six h0re h1ra
  intro mv hmv m hm
  by_cases h0ra : mv = ⟨false,true,0⟩
  · subst mv
    exact child0RA_weighted m hm
  by_cases h1rb : mv = ⟨true,true,1⟩
  · subst mv
    exact child1RB_weighted m hm
  · exact h mv (unresolvedAfter1LB0RB0RE1RA0RA1RB_mem hmv h0ra h1rb) m hm

theorem cover_of_four
    (h0re : ∀ e ∈ BB6.Agent1Raw46_0Re.frontier, Cover (WeightedBound 7014) e.2)
    (h1ra : ∀ e ∈ BB6.Agent1Raw46_1Ra.frontier, Cover (WeightedBound 7014) e.2)
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RE1RA0RA1RB,
      Cover (WeightedBound 7014) (child mv)) :
    Cover (WeightedBound 7014) parent :=
  .leaf parent (weighted_of_four h0re h1ra (fun mv hm => (h mv hm).sound))

#check parent_table_after1LB0RB0RE1RA
#check c1RB_parent_table
#check c1RE_parent_table
#check c1RA_parent_table
#check unresolvedAfter1LB0RB0RE1RA_length
#check child1LB_eq
#check child0RB_eq
#check child0RE_eq
#check child1RA_eq
#check child1LB_weighted
#check child0RB_weighted
#check child0RE_weighted
#check child1RA_weighted
#check weighted_of_six
#check cover_of_six
#check child0RA_eq
#check child1RB_eq
#check child0RA_weighted
#check child1RB_weighted
#check unresolvedAfter1LB0RB0RE1RA0RA1RB_length
#check weighted_of_four
#check cover_of_four
#check BB6.Agent12Raw46OneLB.parent_table
#check BB6.Agent12Raw46OneLB.all_completions
#check BB6.Agent12Raw46OneLB.cover
#check BB6.Agent10Raw46C1RB.all_completions
#check BB6.Agent10Raw46C1RB.cover
#check BB6.Agent1Raw46_0Re.parent_table
#check BB6.Agent1Raw46_0Re.parent_refinement
#check BB6.Agent1Raw46_0Re.frontier_count
#check BB6.Agent1Raw46_0Re.frontier_mass
#check BB6.Agent1Raw46_1Ra.parent_table
#check BB6.Agent1Raw46_1Ra.parent_refinement
#check BB6.Agent1Raw46_1Ra.frontier_count
#check BB6.Agent1Raw46_1Ra.frontier_mass
#check BB6.Agent1Raw46_0Ra.parent_table
#check BB6.Agent1Raw46_0Ra.parent_root
#check BB6.Agent1Raw46_0Ra.parent_nohalt
#check BB6.Agent1Raw46_0Ra.parent_support
#check BB6.Agent1Raw46_0Ra.parent_query
#check BB6.Agent1Raw46_0Ra.frontier_count
#check BB6.Agent1Raw46_0Ra.frontier_mass
#check BB6.Agent1Raw46_0Ra.parent_cover
#check BB6.Agent1Raw46_1Rb.parent_table
#check BB6.Agent1Raw46_1Rb.parent_root
#check BB6.Agent1Raw46_1Rb.parent_nohalt
#check BB6.Agent1Raw46_1Rb.parent_support
#check BB6.Agent1Raw46_1Rb.parent_query
#check BB6.Agent1Raw46_1Rb.frontier_count
#check BB6.Agent1Raw46_1Rb.frontier_mass
#check BB6.Agent1Raw46_1Rb.parent_cover

#print axioms parent_table_after1LB0RB0RE1RA
#print axioms c1RB_parent_table
#print axioms c1RE_parent_table
#print axioms c1RA_parent_table
#print axioms unresolvedAfter1LB0RB0RE1RA_length
#print axioms child1LB_eq
#print axioms child0RB_eq
#print axioms child0RE_eq
#print axioms child1RA_eq
#print axioms child1LB_weighted
#print axioms child0RB_weighted
#print axioms child0RE_weighted
#print axioms child1RA_weighted
#print axioms weighted_of_six
#print axioms cover_of_six
#print axioms child0RA_eq
#print axioms child1RB_eq
#print axioms child0RA_weighted
#print axioms child1RB_weighted
#print axioms unresolvedAfter1LB0RB0RE1RA0RA1RB_length
#print axioms weighted_of_four
#print axioms cover_of_four
#print axioms BB6.Agent12Raw46OneLB.parent_table
#print axioms BB6.Agent12Raw46OneLB.all_completions
#print axioms BB6.Agent12Raw46OneLB.cover
#print axioms BB6.Agent10Raw46C1RB.all_completions
#print axioms BB6.Agent10Raw46C1RB.cover
#print axioms BB6.Agent1Raw46_0Re.parent_table
#print axioms BB6.Agent1Raw46_0Re.parent_refinement
#print axioms BB6.Agent1Raw46_0Re.frontier_count
#print axioms BB6.Agent1Raw46_0Re.frontier_mass
#print axioms BB6.Agent1Raw46_1Ra.parent_table
#print axioms BB6.Agent1Raw46_1Ra.parent_refinement
#print axioms BB6.Agent1Raw46_1Ra.frontier_count
#print axioms BB6.Agent1Raw46_1Ra.frontier_mass
#print axioms BB6.Agent1Raw46_0Ra.parent_table
#print axioms BB6.Agent1Raw46_0Ra.parent_root
#print axioms BB6.Agent1Raw46_0Ra.parent_nohalt
#print axioms BB6.Agent1Raw46_0Ra.parent_support
#print axioms BB6.Agent1Raw46_0Ra.parent_query
#print axioms BB6.Agent1Raw46_0Ra.frontier_count
#print axioms BB6.Agent1Raw46_0Ra.frontier_mass
#print axioms BB6.Agent1Raw46_0Ra.parent_cover
#print axioms BB6.Agent1Raw46_1Rb.parent_table
#print axioms BB6.Agent1Raw46_1Rb.parent_root
#print axioms BB6.Agent1Raw46_1Rb.parent_nohalt
#print axioms BB6.Agent1Raw46_1Rb.parent_support
#print axioms BB6.Agent1Raw46_1Rb.parent_query
#print axioms BB6.Agent1Raw46_1Rb.frontier_count
#print axioms BB6.Agent1Raw46_1Rb.frontier_mass
#print axioms BB6.Agent1Raw46_1Rb.parent_cover

end BB6.Agent12Raw46
