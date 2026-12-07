import Raw47Canonical37ConditionalAfterRaw112

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49Canonical37Membership
open BB6Coverage BB6.Agent50TNFPilot BB6.Agent31StableParentBatch
open BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent29Raw47AfterRaw112Conditional

/-- Raw49's exact path-addressed parent: B0=1RC, C0=0RD, D0=1LD,
    followed by the sibling D1=1RC. -/
abbrev p49 : PartialMachine :=
  refine (pathEnd root 2 (path.take 3)).1 (3,true) (some ⟨true,true,2⟩)

/-- The literal seven-hole Raw49 parent table. -/
def raw49Parent : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true  => some (some ⟨true,true,2⟩)
  | _,_ => none

/-- The path-addressed parent is exactly the literal Raw49 table. -/
theorem p49_literal : p49 = raw49Parent := sameTable_sound (by decide)

/-- The path-addressed table is rooted at the common blank first transition. -/
theorem p49_root :
    p49 initialSlot = some (some ⟨true,true,1⟩) := by decide

/-- Raw49 occurs exactly once in the source roster38, before Raw47 is removed. -/
theorem p49_count38 :
    (BB6.Agent29Raw47AfterRaw112Conditional.baseRoster.filter (fun e => sameTable e.2 p49)).length = 1 := by decide

/-- Canonical source keys are paths of Move, not the external JSON row
    indices. This is the exact Raw49 path, not a numeric label. -/
def raw49Path : List Move :=
  [⟨true,true,2⟩,⟨false,true,3⟩,⟨true,false,3⟩,⟨true,true,2⟩]

/-- The unique source-roster occurrence carries the exact Raw49 path. -/
theorem p49_id38 :
    (BB6.Agent29Raw47AfterRaw112Conditional.baseRoster.filter (fun e => sameTable e.2 p49)).map Prod.fst = [raw49Path] := by decide

/-- Raw49 is distinct from the only parent removed at the Raw47 step. -/
theorem p49_distinct_p47 : ¬ sameTable p49 p47 := by decide

/-- Therefore the exact Raw49 parent survives in the actual source-defined
    roster37, not merely in the reconstructed JSON index. -/
theorem p49_count37 :
    (BB6.Agent29Raw47AfterRaw112Conditional.roster37.filter (fun e => sameTable e.2 p49)).length = 1 := by decide

/-- The surviving Canonical37 occurrence retains the exact Raw49 path. -/
theorem p49_id37 :
    (BB6.Agent29Raw47AfterRaw112Conditional.roster37.filter (fun e => sameTable e.2 p49)).map Prod.fst = [raw49Path] := by decide

#print axioms p49_literal
#print axioms p49_root
#print axioms p49_count38
#print axioms p49_id38
#print axioms p49_distinct_p47
#print axioms p49_count37
#print axioms p49_id37
end BB6.Agent19Raw49Canonical37Membership
