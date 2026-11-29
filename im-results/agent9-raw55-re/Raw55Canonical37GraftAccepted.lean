import Raw47Canonical37AfterRaw112
import CanonicalRosterRefinement
import Raw55SiblingProgressAccepted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Canonical37 graft using only the four individually source-accepted Raw55 E1
branch Covers (0RA, 0RE, 1LC, 1RD). This alternative deliberately excludes
the unfinished RB source gate. It replaces one seven-hole Raw55 parent by
241 five-hole residual Cover obligations; the result is conditional, not an
unconditional BB(6) upper bound.
-/

namespace BB6.Agent9Raw55Canonical37GraftAccepted

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent47CanonicalRefinement
open BB6.Agent50TNFPilot
open BB6.Agent31FourHoleRoster

abbrev raw55Parent : PartialMachine := BB6.Agent25Raw55Cut.parent
abbrev raw55Replacement := BB6.Agent9Raw55SiblingProgressAccepted.remaining
noncomputable abbrev baseRoster := BB6.Agent29Raw47AfterRaw112.roster37

theorem raw55_parent_count37 :
    (baseRoster.filter (fun e => sameTable e.2 raw55Parent)).length = 1 := by
  decide

noncomputable def canonical37RefinedRoster :=
  graftRoster raw55Parent raw55Replacement baseRoster

theorem canonical37Refined_count : canonical37RefinedRoster.length = 277 := by
  decide

theorem raw55_removed_absent :
    (canonical37RefinedRoster.filter
      (fun e => sameTable e.2 raw55Parent)).length = 0 := by
  decide

/-- Quotient-to-quotient graft, preserving the existing TNF state-permutation
    relation rather than assuming raw roster membership is symmetric. -/
theorem quotient_graft_sound {B : Nat} {r p : PartialMachine}
    {roster replacement : List (List Move × PartialMachine)}
    (hroot : ∀ m, compatible r m →
      WeightedBound B m ∨ ∃ e ∈ roster, TNFQuotientCompatible e.2 m)
    (hlocal : ∀ m, TNFQuotientCompatible p m →
      WeightedBound B m ∨ ∃ e ∈ replacement, TNFQuotientCompatible e.2 m) :
    ∀ m, compatible r m →
      WeightedBound B m ∨ ∃ e ∈ graftRoster p replacement roster,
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
        exact ⟨e,he,by simp only [graftEntry,ht,if_true];
          exact List.mem_map.mpr ⟨e',he',rfl⟩⟩
    · exact Or.inr ⟨e,List.mem_flatMap.mpr ⟨e,he,by simp [graftEntry,ht]⟩,hq⟩

/-- The accepted-subset Raw55 conditional complement is at the global
    champion threshold. -/
theorem raw55_local_sound_6766859 :
    ∀ m, TNFQuotientCompatible raw55Parent m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ raw55Replacement, TNFQuotientCompatible e.2 m :=
  BB6.Agent9Raw55SiblingProgressAccepted.refined

/-- Replace exactly one Canonical37 representative by the 241 residual
    five-hole Raw55 obligations. The other 36 representatives are retained. -/
theorem canonical37Refined_sound :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ canonical37RefinedRoster, TNFQuotientCompatible e.2 m :=
  quotient_graft_sound BB6.Agent29Raw47AfterRaw112.sound_integrated
    raw55_local_sound_6766859

theorem raw55_completion_mass_delta :
    25^7 - 241 * 25^5 = 384 * 25^5 := by norm_num

/-- If every one of the 277 refined residual Covers is discharged, the
    champion lower-bound witness and the global graft prove exact BB(6). -/
theorem conditional_exact_at_champion
    (hLeaves : ∀ e ∈ canonical37RefinedRoster,
      Cover (WeightedBound (BB6.Agent31ChampionArithmetic.proposedTM63Moves + 7)) e.2) :
    ExactBB6 (BB6.Agent31ChampionArithmetic.proposedTM63Moves + 7) :=
  BB6.Agent29Raw47AfterRaw112.exact_from_quotient_roster
    BB6.Agent29Raw47AfterRaw112.hB
    canonical37Refined_sound hLeaves
    BB6.Agent29Raw47AfterRaw112.champion

#print axioms raw55_parent_count37
#print axioms canonical37Refined_count
#print axioms raw55_removed_absent
#print axioms raw55_local_sound_6766859
#print axioms canonical37Refined_sound
#print axioms raw55_completion_mass_delta
#print axioms conditional_exact_at_champion

end BB6.Agent9Raw55Canonical37GraftAccepted
