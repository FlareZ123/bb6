import Raw46Root
import Raw46OneLBData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent12Raw46OneLB

/-- The literal five-transition parent whose first unresolved query is C1. -/
theorem parent_table_after1LB :
    tableOK parent (fun s => match s.1.val,s.2 with
      | 0,false => some (some ⟨true,true,1⟩)
      | 1,false => some (some ⟨true,true,2⟩)
      | 2,false => some (some ⟨false,true,3⟩)
      | 3,false => some (some ⟨true,false,3⟩)
      | 3,true => some (some ⟨false,false,2⟩)
      | _,_ => none) = true := by decide

/-- Remove the now-certified C1=1LB child from the ten-child root frontier. -/
def unresolvedAfter1LB : List Move :=
  unresolved.filter (fun mv => decide (mv ≠ ⟨true,false,1⟩))

theorem unresolvedAfter1LB_length : unresolvedAfter1LB.length = 9 := by decide

theorem unresolvedAfter1LB_mem {mv : Move}
    (hm : mv ∈ unresolved) (hne : mv ≠ ⟨true,false,1⟩) :
    mv ∈ unresolvedAfter1LB := by
  simpa [unresolvedAfter1LB, hne] using hm

/-- The oneLB generator's parent is definitionally the Raw46 root's C1=1LB child. -/
theorem child1LB_eq : child ⟨true,false,1⟩ = BB6.Agent12Raw46OneLB.parent := by
  rfl

/-- Discharge C1=1LB at bound 7014 using its complete bound-2135 Cover. -/
theorem child1LB_weighted :
    ∀ m, compatible (child ⟨true,false,1⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent12Raw46OneLB.parent m := by
    simpa [child1LB_eq] using hm
  have h := BB6.Agent12Raw46OneLB.cover.sound m hm'
  intro k d hk hd
  exact Nat.le_trans (h k d hk hd) (by decide : 2135 ≤ 7014)

/-- Raw46's root weighted bound now has nine, rather than ten, residual C1 Covers. -/
theorem weighted_of_nine
    (h : ∀ mv ∈ unresolvedAfter1LB,
      ∀ m, compatible (child mv) m → WeightedBound 7014 m) :
    ∀ m, compatible parent m → WeightedBound 7014 m := by
  apply weighted_of_children
  intro mv hmv m hm
  by_cases h1 : mv = ⟨true,false,1⟩
  · subst mv
    exact child1LB_weighted m hm
  · exact h mv (unresolvedAfter1LB_mem hmv h1) m hm

theorem cover_of_nine
    (h : ∀ mv ∈ unresolvedAfter1LB,
      Cover (WeightedBound 7014) (child mv)) :
    Cover (WeightedBound 7014) parent :=
  .leaf parent (weighted_of_nine (fun mv hm => (h mv hm).sound))

#check parent_table_after1LB
#check unresolvedAfter1LB_length
#check child1LB_eq
#check child1LB_weighted
#check weighted_of_nine
#check cover_of_nine
#check BB6.Agent12Raw46OneLB.cover
#print axioms parent_table_after1LB
#print axioms unresolvedAfter1LB_length
#print axioms child1LB_eq
#print axioms child1LB_weighted
#print axioms weighted_of_nine
#print axioms cover_of_nine
#print axioms BB6.Agent12Raw46OneLB.parent_table
#print axioms BB6.Agent12Raw46OneLB.all_completions
#print axioms BB6.Agent12Raw46OneLB.cover
end BB6.Agent12Raw46
