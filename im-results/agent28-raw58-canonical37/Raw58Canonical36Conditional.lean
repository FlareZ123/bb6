import Raw58Canonical37Membership

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Conditional Canonical37 -> Canonical36 successor using the independently
source-accepted Raw58 E1=0RA whole-parent Cover. The only remaining premise
for the predecessor is the accepted Raw47 Cover; all exact membership and
cardinality checks are in Raw58Canonical37Membership.
-/

namespace BB6.Agent28Raw58Canonical36Conditional

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6ChampionArithmetic

abbrev p58 : PartialMachine := BB6.Agent28Raw58Canonical37Membership.p58
abbrev p47 : PartialMachine := BB6.Agent29Raw47AfterRaw112Conditional.p47
noncomputable abbrev baseRoster := BB6.Agent28Raw58Canonical37Membership.roster37

abbrev removedParents : List PartialMachine := [p58]

theorem parents_root :
    ∀ p ∈ removedParents,
      p initialSlot = some (some ⟨true,true,1⟩) := by
  intro p hp
  have he : p = p58 := by simpa [removedParents] using hp
  subst p
  exact BB6.Agent28Raw58Canonical37Membership.p58_root

theorem parents_cover :
    ∀ p ∈ removedParents, Cover (WeightedBound 6766859) p := by
  intro p hp
  have he : p = p58 := by simpa [removedParents] using hp
  subst p
  exact liftCover (by decide)
    (BB6.Agent4Raw58Exact.coverRaw58 3055746 (by decide))

noncomputable def roster36 := removeParents removedParents baseRoster

theorem count36 : roster36.length = 36 := by decide

theorem raw58_removed :
    (roster36.filter (fun e => sameTable e.2 p58)).length = 0 := by
  decide

theorem conditional_sound
    (hRaw47 : Cover (WeightedBound 6766859) p47) :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster36, TNFQuotientCompatible e.2 m := by
  apply removeParents_sound
    (parents := removedParents)
    (roster := baseRoster)
    (BB6.Agent29Raw47AfterRaw112Conditional.conditional_sound hRaw47)
    parents_root parents_cover

theorem conditional_exact_at_champion
    (hRaw47 : Cover (WeightedBound 6766859) p47)
    (hLeaves : ∀ e ∈ roster36,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    (conditional_sound hRaw47) hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

#print axioms count36
#print axioms raw58_removed
#print axioms conditional_sound
#print axioms conditional_exact_at_champion

end BB6.Agent28Raw58Canonical36Conditional
