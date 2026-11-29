import Raw112Canonical38AfterRaw39
import CanonicalRosterRefinement
import Raw55SiblingProgress

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55Canonical38Graft

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier
open BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6.Agent50TNFPilot
open BB6ChampionArithmetic

abbrev raw55Parent : PartialMachine := BB6.Agent25Raw55Cut.parent
abbrev raw55Replacement := BB6.Agent9Raw55SiblingProgress.remaining
noncomputable abbrev baseRoster :=
  BB6.Agent10Raw112Canonical38AfterRaw39.roster38

/-- Raw55 is checked against the current source-accepted Canonical38 roster,
    not the superseded Canonical64 roster. -/
theorem raw55_parent_count38 :
    (baseRoster.filter (fun e => sameTable e.2 raw55Parent)).length = 1 := by
  decide

/-- Replace the unique Raw55 entry by its four-sibling 247-leaf refinement. -/
noncomputable def canonical38RefinedRoster :=
  graftRoster raw55Parent raw55Replacement baseRoster

theorem canonical38Refined_count :
    canonical38RefinedRoster.length = 284 := by
  decide

theorem raw55_removed_absent :
    (canonical38RefinedRoster.filter
      (fun e => sameTable e.2 raw55Parent)).length = 0 := by
  decide

theorem raw55_local_sound_6766859 :
    ∀ m, TNFQuotientCompatible raw55Parent m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ raw55Replacement, TNFQuotientCompatible e.2 m :=
  BB6.Agent9Raw55SiblingProgress.refined

/-- Quotient-to-quotient graft: retain every unmatched base representative
    and replace only the exact Raw55 entry by its certified local complement. -/
theorem quotient_graft_sound {B : Nat} {r p : PartialMachine}
    {roster replacement : List (List Move × PartialMachine)}
    (hroot : ∀ m, compatible r m →
      WeightedBound B m ∨ ∃ e ∈ roster, TNFQuotientCompatible e.2 m)
    (hlocal : ∀ m, TNFQuotientCompatible p m →
      WeightedBound B m ∨
        ∃ e ∈ replacement, TNFQuotientCompatible e.2 m) :
    ∀ m, compatible r m →
      WeightedBound B m ∨
        ∃ e ∈ graftRoster p replacement roster,
          TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases hroot m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases ht : sameTable e.2 p = true
    · have eq : e.2 = p := sameTable_sound ht
      rcases hlocal m (eq ▸ hq) with hb | ⟨e',he',hq'⟩
      · exact Or.inl hb
      · refine Or.inr ⟨(e.1 ++ e'.1,e'.2),?_,hq'⟩
        apply List.mem_flatMap.mpr
        exact ⟨e,he,by simp only [graftEntry,ht,if_true]; exact List.mem_map.mpr ⟨e',he',rfl⟩⟩
    · exact Or.inr ⟨e,List.mem_flatMap.mpr ⟨e,he,by simp [graftEntry,ht]⟩,hq⟩

/-- The source-accepted Canonical38 frontier with Raw55 refined from one
    seven-hole parent to 247 five-hole residual Cover obligations. -/
theorem canonical38Refined_sound :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ canonical38RefinedRoster, TNFQuotientCompatible e.2 m :=
  quotient_graft_sound
    BB6.Agent10Raw112Canonical38AfterRaw39.sound_integrated
    raw55_local_sound_6766859

theorem raw55_completion_mass_delta :
    25^7 - 247 * 25^5 = 378 * 25^5 := by norm_num

/-- Exactness is now conditional on Covers of the 284 representatives in the
    refined Canonical38 roster; this theorem does not assert those Covers. -/
theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ canonical38RefinedRoster,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    canonical38Refined_sound hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

#print axioms raw55_parent_count38
#print axioms canonical38Refined_count
#print axioms raw55_removed_absent
#print axioms raw55_local_sound_6766859
#print axioms canonical38Refined_sound
#print axioms raw55_completion_mass_delta
#print axioms exact_at_champion_score

end BB6.Agent9Raw55Canonical38Graft
