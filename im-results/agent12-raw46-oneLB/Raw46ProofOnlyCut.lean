import Raw46ProofOnlySelected
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46ProofOnly
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent12Raw46CoverJoin

theorem parent_path : FirstHolePath parent 4 := by
  have h := pathOK_sound root 2 route FirstHolePath.root (by decide)
  exact h

theorem parent_table : tableOK parent (fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,false,2⟩)
  | _,_ => none) = true := by decide

theorem parent_query : zipQueryOK 2135 parent 9 (1,true) = true := by decide

theorem cover_of_six
  (h0LE : Cover (WeightedBound 2135) (refine parent (1,true) (some ⟨false,false,4⟩)))
  (h0RA : Cover (WeightedBound 2135) (refine parent (1,true) (some ⟨false,true,0⟩)))
  (h0RE : Cover (WeightedBound 2135) (refine parent (1,true) (some ⟨false,true,4⟩)))
  (h1LE : Cover (WeightedBound 2135) (refine parent (1,true) (some ⟨true,false,4⟩)))
  (h1RA : Cover (WeightedBound 2135) (refine parent (1,true) (some ⟨true,true,0⟩)))
  (h1RE : Cover (WeightedBound 2135) (refine parent (1,true) (some ⟨true,true,4⟩))) :
  Cover (WeightedBound 2135) parent := by
  apply coverSplit (cut := 4) (n := 9) (s := (1,true)) parent_root parent_support (by decide) parent_query
  intro mv hmv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact cover_0LA
  · exact h0RA
  · exact cover_1LA
  · exact h1RA
  · exact cover_0LB
  · exact cover_0RB
  · exact cover_1LB
  · exact cover_1RB
  · exact cover_0LC
  · exact cover_0RC
  · exact cover_1LC
  · exact cover_1RC
  · exact cover_0LD
  · exact cover_0RD
  · exact cover_1LD
  · exact cover_1RD
  · exact h0LE
  · exact h0RE
  · exact h1LE
  · exact h1RE
  all_goals change 5 ≤ 4 at hmv; omega

#print axioms parent_path
#print axioms parent_table
#print axioms parent_query
#print axioms cover_of_six
end BB6.Agent12Raw46ProofOnly
