import Raw46Root
import Raw46OneLBData
import Raw46C1RBData
import Raw46_0Re
import Raw46_1Ra
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent12Raw46OneLB
theorem parent_table_after1LB0RB0RE1RA :
    tableOK parent (fun s => match s.1.val,s.2 with
      | 0,false => some (some ⟨true,true,1⟩)
      | 1,false => some (some ⟨true,true,2⟩)
      | 2,false => some (some ⟨false,true,3⟩)
      | 3,false => some (some ⟨true,false,3⟩)
      | 3,true => some (some ⟨false,false,2⟩)
      | _,_ => none) = true := by decide
theorem c1RB_parent_table :
    tableOK BB6.Agent10Raw46C1RB.parent (fun s => match s.1.val,s.2 with
      | 0,false => some (some ⟨true,true,1⟩)
      | 1,false => some (some ⟨true,true,2⟩)
      | 2,false => some (some ⟨false,true,3⟩)
      | 2,true => some (some ⟨false,true,1⟩)
      | 3,false => some (some ⟨true,false,3⟩)
      | 3,true => some (some ⟨false,false,2⟩)
      | _,_ => none) = true := by decide
theorem c1RE_parent_table :
    tableOK BB6.Agent1Raw46_0Re.parent (fun s => match s.1.val,s.2 with
      | 0,false => some (some ⟨true,true,1⟩)
      | 1,false => some (some ⟨true,true,2⟩)
      | 2,false => some (some ⟨false,true,3⟩)
      | 2,true => some (some ⟨false,true,4⟩)
      | 3,false => some (some ⟨true,false,3⟩)
      | 3,true => some (some ⟨false,false,2⟩)
      | _,_ => none) = true := by exact BB6.Agent1Raw46_0Re.parent_table
theorem c1RA_parent_table :
    tableOK BB6.Agent1Raw46_1Ra.parent (fun s => match s.1.val,s.2 with
      | 0,false => some (some ⟨true,true,1⟩)
      | 1,false => some (some ⟨true,true,2⟩)
      | 2,false => some (some ⟨false,true,3⟩)
      | 2,true => some (some ⟨true,true,0⟩)
      | 3,false => some (some ⟨true,false,3⟩)
      | 3,true => some (some ⟨false,false,2⟩)
      | _,_ => none) = true := by exact BB6.Agent1Raw46_1Ra.parent_table
def unresolvedAfter1LB0RB0RE1RA : List Move :=
  unresolved.filter (fun mv =>
    decide (mv ≠ ⟨true,false,1⟩ ∧ mv ≠ ⟨false,true,1⟩ ∧
            mv ≠ ⟨false,true,4⟩ ∧ mv ≠ ⟨true,true,0⟩))
theorem unresolvedAfter1LB0RB0RE1RA_length :
    unresolvedAfter1LB0RB0RE1RA.length = 6 := by decide
theorem unresolvedAfter1LB0RB0RE1RA_mem {mv : Move}
    (hm : mv ∈ unresolved)
    (hne1lb : mv ≠ ⟨true,false,1⟩)
    (hne0rb : mv ≠ ⟨false,true,1⟩)
    (hne0re : mv ≠ ⟨false,true,4⟩)
    (hne1ra : mv ≠ ⟨true,true,0⟩) :
    mv ∈ unresolvedAfter1LB0RB0RE1RA := by
  simpa [unresolvedAfter1LB0RB0RE1RA, hne1lb, hne0rb, hne0re, hne1ra] using hm
theorem child1LB_eq : child ⟨true,false,1⟩ = BB6.Agent12Raw46OneLB.parent := by rfl
theorem child0RB_eq : child ⟨false,true,1⟩ = BB6.Agent10Raw46C1RB.parent := by rfl
theorem child0RE_eq : child ⟨false,true,4⟩ = BB6.Agent1Raw46_0Re.parent := by rfl
theorem child1RA_eq : child ⟨true,true,0⟩ = BB6.Agent1Raw46_1Ra.parent := by rfl
theorem child1LB_weighted :
    ∀ m, compatible (child ⟨true,false,1⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent12Raw46OneLB.parent m := by simpa [child1LB_eq] using hm
  have h := BB6.Agent12Raw46OneLB.cover.sound m hm'
  intro k d hk hd
  exact Nat.le_trans (h k d hk hd) (by decide : 2135 ≤ 7014)
theorem child0RB_weighted :
    ∀ m, compatible (child ⟨false,true,1⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent10Raw46C1RB.parent m := by simpa [child0RB_eq] using hm
  have h := BB6.Agent10Raw46C1RB.cover.sound m hm'
  intro k d hk hd
  exact Nat.le_trans (h k d hk hd) (by decide : 179 ≤ 7014)
/-- Use the 0RE cut's exact frontier rather than assuming a whole-child Cover. -/
theorem child0RE_weighted
    (h0re : ∀ e ∈ BB6.Agent1Raw46_0Re.frontier, Cover (WeightedBound 7014) e.2) :
    ∀ m, compatible (child ⟨false,true,4⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent1Raw46_0Re.parent m := by simpa [child0RE_eq] using hm
  have hparent : BB6.Agent46CanonicalCut.weightedTNFBound 7014 BB6.Agent1Raw46_0Re.parent :=
    BB6.Agent1Raw46_0Re.parent_refinement 7014 (by decide)
      (fun e he => by intro m hm; exact (h0re e he).sound m hm)
  exact hparent m hm'
/-- Use the 1RA cut's exact frontier rather than assuming a whole-child Cover. -/
theorem child1RA_weighted
    (h1ra : ∀ e ∈ BB6.Agent1Raw46_1Ra.frontier, Cover (WeightedBound 7014) e.2) :
    ∀ m, compatible (child ⟨true,true,0⟩) m → WeightedBound 7014 m := by
  intro m hm
  have hm' : compatible BB6.Agent1Raw46_1Ra.parent m := by simpa [child1RA_eq] using hm
  have hparent : BB6.Agent46CanonicalCut.weightedTNFBound 7014 BB6.Agent1Raw46_1Ra.parent :=
    BB6.Agent1Raw46_1Ra.parent_refinement 7014 (by decide)
      (fun e he => by intro m hm; exact (h1ra e he).sound m hm)
  exact hparent m hm'
theorem weighted_of_six
    (h0re : ∀ e ∈ BB6.Agent1Raw46_0Re.frontier, Cover (WeightedBound 7014) e.2)
    (h1ra : ∀ e ∈ BB6.Agent1Raw46_1Ra.frontier, Cover (WeightedBound 7014) e.2)
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RE1RA,
      ∀ m, compatible (child mv) m → WeightedBound 7014 m) :
    ∀ m, compatible parent m → WeightedBound 7014 m := by
  apply weighted_of_children
  intro mv hmv m hm
  by_cases h1lb : mv = ⟨true,false,1⟩
  · subst mv
    exact child1LB_weighted m hm
  by_cases h0rb : mv = ⟨false,true,1⟩
  · subst mv
    exact child0RB_weighted m hm
  by_cases h0reEq : mv = ⟨false,true,4⟩
  · subst mv
    exact child0RE_weighted h0re m hm
  by_cases h1raEq : mv = ⟨true,true,0⟩
  · subst mv
    exact child1RA_weighted h1ra m hm
  · exact h mv (unresolvedAfter1LB0RB0RE1RA_mem hmv h1lb h0rb h0reEq h1raEq) m hm
theorem cover_of_six
    (h0re : ∀ e ∈ BB6.Agent1Raw46_0Re.frontier, Cover (WeightedBound 7014) e.2)
    (h1ra : ∀ e ∈ BB6.Agent1Raw46_1Ra.frontier, Cover (WeightedBound 7014) e.2)
    (h : ∀ mv ∈ unresolvedAfter1LB0RB0RE1RA, Cover (WeightedBound 7014) (child mv)) :
    Cover (WeightedBound 7014) parent :=
  .leaf parent (weighted_of_six h0re h1ra (fun mv hm => (h mv hm).sound))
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
end BB6.Agent12Raw46
