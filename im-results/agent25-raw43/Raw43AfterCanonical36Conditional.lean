import Raw42Canonical36AfterRaw47

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Source-accepted component of the Canonical35 successor (CI run 47708579119).
It consumes the actual integrated Raw42 theorem, not a new copy of its proof.
The Raw43 Cover is the sole additional premise. The final accepted wrapper is
Raw43Canonical35AfterRaw42.lean.
-/

namespace BB6.Agent25Raw43AfterCanonical36Conditional

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6ChampionArithmetic

/-- Raw43 = 1RB---_1RC---_0RD---_1LD0RB_------_------. -/
def p43 : PartialMachine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some (some ⟨true, true, 1⟩)
  | 1, false => some (some ⟨true, true, 2⟩)
  | 2, false => some (some ⟨false, true, 3⟩)
  | 3, false => some (some ⟨true, false, 3⟩)
  | 3, true  => some (some ⟨false, true, 1⟩)
  | _, _ => none

noncomputable abbrev baseRoster :=
  BB6.Agent10Raw42Canonical36AfterRaw47.roster36
abbrev removedParents : List PartialMachine := [p43]

theorem parent_count36 :
    (baseRoster.filter (fun e => sameTable e.2 p43)).length = 1 := by
  decide

theorem parent_root :
    p43 initialSlot = some (some ⟨true, true, 1⟩) := by
  decide

theorem parents_root :
    ∀ p ∈ removedParents,
      p initialSlot = some (some ⟨true, true, 1⟩) := by
  intro p hp
  have he : p = p43 := by simpa [removedParents] using hp
  subst p
  exact parent_root

theorem parents_cover
    (hp : Cover (WeightedBound 6766859) p43) :
    ∀ p ∈ removedParents, Cover (WeightedBound 6766859) p := by
  intro p hmem
  have he : p = p43 := by simpa [removedParents] using hmem
  subst p
  exact hp

noncomputable def roster35 := removeParents removedParents baseRoster

theorem count35 : roster35.length = 35 := by
  decide

theorem removed_parent_absent :
    (roster35.filter (fun e => sameTable e.2 p43)).length = 0 := by
  decide

theorem conditional_sound
    (hp : Cover (WeightedBound 6766859) p43) :
    ∀ m, compatible root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ roster35, TNFQuotientCompatible e.2 m := by
  apply removeParents_sound (parents := removedParents)
    (roster := baseRoster)
    BB6.Agent10Raw42Canonical36AfterRaw47.sound_integrated
    parents_root (parents_cover hp)

theorem conditional_exact_at_champion
    (hp : Cover (WeightedBound 6766859) p43)
    (hLeaves : ∀ e ∈ roster35,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    (conditional_sound hp) hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

#print axioms parent_count36
#print axioms count35
#print axioms removed_parent_absent
#print axioms conditional_sound
#print axioms conditional_exact_at_champion

end BB6.Agent25Raw43AfterCanonical36Conditional
