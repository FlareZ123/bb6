import Raw43Canonical35AfterRaw42
import Raw49Canonical37Membership

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Prepared successor step after the accepted Raw42 -> Raw43 Canonical35 chain.
The only new premise is the complete Raw49 parent Cover at the common global
floor. Exact membership is recomputed against the actual Canonical35 roster;
the Raw49 membership in Canonical37 is not assumed to survive implicitly.
-/

namespace BB6.Agent24Raw49AfterCanonical35Conditional

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6ChampionArithmetic

abbrev p49 : PartialMachine :=
  BB6.Agent19Raw49Canonical37Membership.p49

noncomputable abbrev baseRoster :=
  BB6.Agent25Raw43Canonical35AfterRaw42.roster35

abbrev removedParents : List PartialMachine := [p49]

/-- Raw49 must still occur exactly once after the Raw42 and Raw43 removals. -/
theorem parent_count35 :
    (baseRoster.filter (fun e => sameTable e.2 p49)).length = 1 := by
  decide

/-- The surviving Canonical35 occurrence must retain the exact Raw49 source path. -/
theorem parent_id35 :
    (baseRoster.filter (fun e => sameTable e.2 p49)).map Prod.fst = [BB6.Agent19Raw49Canonical37Membership.raw49Path] := by
  decide

theorem parent_root :
    p49 initialSlot = some (some ⟨true,true,1⟩) :=
  BB6.Agent19Raw49Canonical37Membership.p49_root

theorem parents_root :
    ∀ p ∈ removedParents,
      p initialSlot = some (some ⟨true,true,1⟩) := by
  intro p hp
  have he : p = p49 := by simpa [removedParents] using hp
  subst p
  exact parent_root

theorem parents_cover
    (hp : Cover (WeightedBound 6766859) p49) :
    ∀ p ∈ removedParents, Cover (WeightedBound 6766859) p := by
  intro p hmem
  have he : p = p49 := by simpa [removedParents] using hmem
  subst p
  exact hp

noncomputable def roster34 := removeParents removedParents baseRoster

theorem count34 : roster34.length = 34 := by
  decide

theorem removed_parent_absent :
    (roster34.filter (fun e => sameTable e.2 p49)).length = 0 := by
  decide

/-- Conditional 35 -> 34 successor: all other Canonical35 obligations are
    preserved, with Raw49's complete parent Cover as the sole new premise. -/
theorem conditional_sound
    (hp : Cover (WeightedBound 6766859) p49) :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster34, TNFQuotientCompatible e.2 m := by
  apply removeParents_sound (parents := removedParents)
    (roster := baseRoster)
    BB6.Agent25Raw43Canonical35AfterRaw42.sound_integrated
    parents_root (parents_cover hp)

/-- If the remaining 34 residual Covers are supplied at the champion score,
    the exact BB(6) result follows. -/
theorem conditional_exact_at_champion
    (hp : Cover (WeightedBound 6766859) p49)
    (hLeaves : ∀ e ∈ roster34,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    (conditional_sound hp) hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

#print axioms parent_count35
#print axioms parent_id35
#print axioms parent_root
#print axioms count34
#print axioms removed_parent_absent
#print axioms conditional_sound
#print axioms conditional_exact_at_champion

end BB6.Agent24Raw49AfterCanonical35Conditional
