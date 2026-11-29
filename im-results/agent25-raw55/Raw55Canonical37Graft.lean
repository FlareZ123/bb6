import Raw47Canonical37AfterRaw112
import Raw55SourceProgress
import CanonicalRosterRefinement

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Source-level graft of the Raw55 D1=0RE residual into the current Canonical37
frontier (after the accepted Raw39, Raw112 and Raw47 removals). The local
Raw55 branch refinement is conditional: it replaces one seven-hole parent
with 235 five-hole obligations. This is not a net reduction in obligation
count and does not claim an exact BB(6) upper bound.
-/

namespace BB6.Agent25Raw55Canonical37Graft

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent47CanonicalRefinement
open BB6.Agent50TNFPilot
open BB6.Agent31FourHoleRoster

abbrev raw55Parent : PartialMachine := BB6.Agent25Raw55Cut.parent
abbrev raw55Replacement := BB6.Agent25Raw55SourceProgress.remaining
noncomputable abbrev baseRoster := BB6.Agent29Raw47AfterRaw112.roster37

theorem raw55_parent_count37 :
    (baseRoster.filter (fun e => sameTable e.2 raw55Parent)).length = 1 := by decide

noncomputable def canonical37RefinedRoster :=
  graftRoster raw55Parent raw55Replacement baseRoster

theorem canonical37Refined_count : canonical37RefinedRoster.length = 271 := by decide

theorem raw55_removed_absent :
    (canonical37RefinedRoster.filter (fun e => sameTable e.2 raw55Parent)).length = 0 := by decide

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
        exact ⟨e,he,by simp only [graftEntry,ht,if_true]; exact List.mem_map.mpr ⟨e',he',rfl⟩⟩
    · exact Or.inr ⟨e,List.mem_flatMap.mpr ⟨e,he,by simp [graftEntry,ht]⟩,hq⟩

/-- The Raw55 conditional complement is already at the global champion bound. -/
theorem raw55_local_sound_6766859 :
    ∀ m, TNFQuotientCompatible raw55Parent m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ raw55Replacement, TNFQuotientCompatible e.2 m :=
  BB6.Agent25Raw55SourceProgress.refined

/-- Current global frontier: 36 other representatives plus 235 explicit
    five-hole Raw55 residuals, all at the champion threshold. -/
theorem canonical37Refined_sound :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ canonical37RefinedRoster, TNFQuotientCompatible e.2 m :=
  quotient_graft_sound BB6.Agent29Raw47AfterRaw112.sound_integrated
    raw55_local_sound_6766859

theorem raw55_completion_mass_delta :
    25^7 - 235 * 25^5 = 390 * 25^5 := by norm_num

#print axioms raw55_parent_count37
#print axioms canonical37Refined_count
#print axioms raw55_removed_absent
#print axioms raw55_local_sound_6766859
#print axioms canonical37Refined_sound
#print axioms raw55_completion_mass_delta

end BB6.Agent25Raw55Canonical37Graft
