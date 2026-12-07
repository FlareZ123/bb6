import Raw47Canonical37AfterRaw112

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
The exact Raw46 removal edge on the source-accepted Canonical37 lineage.
No unconditional Raw46 Cover is assumed here: it remains the explicit premise.
The literal p46 is independent of any artifact-specific local namespace.
-/
namespace BB6.Agent12Raw46Canonical37Conditional

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch BB6ChampionArithmetic

/-- Raw46 = 1RB---_1RC---_0RD---_1LD0LC_------_------. -/
def p46 : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true  => some (some ⟨false, false, 2⟩)
  | _, _ => none

noncomputable abbrev baseRoster :=
  BB6.Agent29Raw47AfterRaw112.roster37
abbrev removedParents : List PartialMachine := [p46]

theorem p46_count37 :
    (baseRoster.filter (fun e => sameTable e.2 p46)).length = 1 := by
  decide

/-- Exact source path: B0=1RC, C0=0RD, D0=1LD, D1=0LC. -/
def raw46Path : List Move :=
  [⟨true,true,2⟩,⟨false,true,3⟩,⟨true,false,3⟩,⟨false,false,2⟩]

theorem p46_id37 :
    (baseRoster.filter (fun e => sameTable e.2 p46)).map Prod.fst = [raw46Path] := by
  decide

theorem p46_root :
    p46 initialSlot = some (some ⟨true, true, 1⟩) := by
  decide

theorem parents_root :
    ∀ p ∈ removedParents, p initialSlot = some (some ⟨true, true, 1⟩) := by
  intro p hp
  have he : p = p46 := by simpa [removedParents] using hp
  subst p
  exact p46_root

theorem parents_cover (h46 : Cover (WeightedBound 6766859) p46) :
    ∀ p ∈ removedParents, Cover (WeightedBound 6766859) p := by
  intro p hp
  have he : p = p46 := by simpa [removedParents] using hp
  subst p
  exact h46

noncomputable def roster36 := removeParents removedParents baseRoster

theorem count36 : roster36.length = 36 := by decide

theorem raw46_removed :
    (roster36.filter (fun e => sameTable e.2 p46)).length = 0 := by
  decide

theorem conditional_sound
    (h46 : Cover (WeightedBound 6766859) p46) :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster36, TNFQuotientCompatible e.2 m := by
  apply removeParents_sound (parents := removedParents)
    (roster := baseRoster)
    BB6.Agent29Raw47AfterRaw112.sound_integrated
    parents_root (parents_cover h46)

theorem conditional_exact_at_champion
    (h46 : Cover (WeightedBound 6766859) p46)
    (hLeaves : ∀ e ∈ roster36,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    (conditional_sound h46) hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

#print axioms p46_count37
#print axioms p46_id37
#print axioms p46_root
#print axioms count36
#print axioms raw46_removed
#print axioms conditional_sound
#print axioms conditional_exact_at_champion

end BB6.Agent12Raw46Canonical37Conditional
