import Raw46RootAfter1LB0RB0RE1RA0RA1RB
import Raw46_1La
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- The C1=1LA child is a source-accepted complete Cover. -/
theorem child1LA_eq :
    child ⟨true,false,0⟩ = BB6.Agent1Raw46_1La.parent := by rfl

theorem child1LA_weighted :
    ∀ m, compatible (child ⟨true,false,0⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent1Raw46_1La.parent m := by
    simpa [child1LA_eq] using hm
  exact BB6.Agent1Raw46_1La.parent_cover.sound m hm'

/-- Remove the newly covered 1LA cylinder from the four-child frontier. -/
def unresolvedAfter1LB0RB0RE1RA0RA1RB1LA : List Move :=
  unresolvedAfter1LB0RB0RE1RA0RA1RB.filter
    (fun mv => decide (mv ≠ ⟨true,false,0⟩))

theorem unresolvedAfter1LB0RB0RE1RA0RA1RB1LA_length :
    unresolvedAfter1LB0RB0RE1RA0RA1RB1LA.length = 3 := by decide

theorem unresolvedAfter1LB0RB0RE1RA0RA1RB1LA_mem {mv : Move}
    (hm : mv ∈ unresolvedAfter1LB0RB0RE1RA0RA1RB)
    (hne1la : mv ≠ ⟨true,false,0⟩) :
    mv ∈ unresolvedAfter1LB0RB0RE1RA0RA1RB1LA := by
  simpa [unresolvedAfter1LB0RB0RE1RA0RA1RB1LA, hne1la] using hm

/-- Raw46 now has three residual whole-child Covers plus the exact 0RE/1RA frontiers. -/
theorem weighted_of_three
    (h0re : ∀ e ∈ BB6.Agent1Raw46_0Re.frontier, Cover (WeightedBound 7014) e.2)
    (h1ra : ∀ e ∈ BB6.Agent1Raw46_1Ra.frontier, Cover (WeightedBound 7014) e.2)
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RE1RA0RA1RB1LA,
      ∀ m, compatible (child mv) m → WeightedBound 7014 m) :
    ∀ m, compatible parent m → WeightedBound 7014 m := by
  apply weighted_of_four h0re h1ra
  intro mv hmv m hm
  by_cases h1la : mv = ⟨true,false,0⟩
  · subst mv
    exact child1LA_weighted m hm
  · exact h mv (unresolvedAfter1LB0RB0RE1RA0RA1RB1LA_mem hmv h1la) m hm

theorem cover_of_three
    (h0re : ∀ e ∈ BB6.Agent1Raw46_0Re.frontier, Cover (WeightedBound 7014) e.2)
    (h1ra : ∀ e ∈ BB6.Agent1Raw46_1Ra.frontier, Cover (WeightedBound 7014) e.2)
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RE1RA0RA1RB1LA,
      Cover (WeightedBound 7014) (child mv)) :
    Cover (WeightedBound 7014) parent :=
  .leaf parent (weighted_of_three h0re h1ra (fun mv hm => (h mv hm).sound))

#check child1LA_eq
#check child1LA_weighted
#check unresolvedAfter1LB0RB0RE1RA0RA1RB1LA_length
#check unresolvedAfter1LB0RB0RE1RA0RA1RB1LA_mem
#check weighted_of_three
#check cover_of_three
#check BB6.Agent1Raw46_1La.frontier_count
#check BB6.Agent1Raw46_1La.frontier_mass
#check BB6.Agent1Raw46_1La.parent_cover
#print axioms BB6.Agent1Raw46_1La.parent_table
#print axioms BB6.Agent1Raw46_1La.parent_root
#print axioms BB6.Agent1Raw46_1La.parent_nohalt
#print axioms BB6.Agent1Raw46_1La.parent_support
#print axioms BB6.Agent1Raw46_1La.parent_query
#print axioms BB6.Agent1Raw46_1La.parent_refinement
#print axioms BB6.Agent1Raw46_1La.frontier_count
#print axioms BB6.Agent1Raw46_1La.frontier_mass
#print axioms BB6.Agent1Raw46_1La.parent_cover
#print axioms BB6.Agent12Raw46.cover_of_four
#print axioms child1LA_eq
#print axioms child1LA_weighted
#print axioms unresolvedAfter1LB0RB0RE1RA0RA1RB1LA_length
#print axioms unresolvedAfter1LB0RB0RE1RA0RA1RB1LA_mem
#print axioms weighted_of_three
#print axioms cover_of_three
end BB6.Agent12Raw46
