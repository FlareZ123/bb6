import Raw47Canonical37ConditionalAfterRaw112
import Raw44Canonical38Membership
import Raw44TopJoinB10LB
import Canonical68StableBatch
import ChampionScoreLowerBound

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent16Raw44Canonical36FromSeven

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent31FourHoleFrontier BB6.Agent31FourHoleRoster
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31StableParentBatch
open BB6.Agent29Raw47AfterRaw112Conditional
open BB6ChampionArithmetic

abbrev roster37 := BB6.Agent29Raw47AfterRaw112Conditional.roster37

def parents : List PartialMachine := [BB6.Agent16Raw44Top.parent]

noncomputable def roster36 : List Entry := removeParents parents roster37

/-- The literal Raw44 parent used by the Canonical37 membership gate is
definitionally the same twelve-slot table used by the Raw44 parent join. -/
theorem raw44_table_eq :
    BB6.Agent16Raw44Top.parent =
      BB6.Agent50Raw44Canonical38.raw44Parent := by
  rfl

theorem raw44_occurs_once :
    (roster37.filter
      (fun e => sameTable e.2 BB6.Agent16Raw44Top.parent)).length = 1 := by
  simpa [raw44_table_eq] using
    BB6.Agent50Raw44Canonical38.raw44_occurs_once

theorem count36 : roster36.length = 36 := by
  decide +kernel

theorem raw44_removed :
    (roster36.filter
      (fun e => sameTable e.2 BB6.Agent16Raw44Top.parent)).length = 0 := by
  decide +kernel

theorem parents_root :
    ∀ p ∈ parents,
      p initialSlot = some (some ⟨true,true,1⟩) := by
  intro p hp
  have he : p = BB6.Agent16Raw44Top.parent := by
    simpa [parents] using hp
  subst p
  exact BB6.Agent16Raw44Top.parent_root

abbrev target : Nat := proposedTM63Moves + 7

theorem floor_le_target : 6766859 ≤ target :=
  BB6.Agent38ChampionThreshold.champion_score_ge_6766859

theorem lb_le_target : BB6.Agent16Raw44B10LBClosed.bound ≤ target :=
  Nat.le_trans BB6.Agent16Raw44TopJoinB10LB.bound_le_pow63
    BB6.Agent38ChampionThreshold.champion_score_ge_pow63

theorem parents_cover
    (hPending7 : ∀ v ∈ BB6.Agent16Raw44TopJoinB10LB.pending,
      Cover (WeightedBound target)
        (BB6.Agent16Raw44Top.child (some v))) :
    ∀ p ∈ parents, Cover (WeightedBound target) p := by
  intro p hp
  have he : p = BB6.Agent16Raw44Top.parent := by
    simpa [parents] using hp
  subst p
  exact BB6.Agent16Raw44TopJoinB10LB.complete target
    (Nat.le_trans (by decide : 7107 ≤ 6766859) floor_le_target)
    lb_le_target hPending7

/-- The Raw44 parent is removed from the 37-entry Canonical37 roster once
its seven remaining top-level child Covers are supplied. -/
theorem conditional_sound
    (hp47 : Cover (WeightedBound 6766859) p47)
    (hPending7 : ∀ v ∈ BB6.Agent16Raw44TopJoinB10LB.pending,
      Cover (WeightedBound target)
        (BB6.Agent16Raw44Top.child (some v))) :
    ∀ m, compatible root m →
      WeightedBound target m ∨
        ∃ e ∈ roster36, TNFQuotientCompatible e.2 m := by
  apply removeParents_sound
    (parents := parents) (roster := roster37) ?_ parents_root (parents_cover hPending7)
  intro m hm
  rcases BB6.Agent29Raw47AfterRaw112Conditional.conditional_sound hp47 m hm with hb | hr
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) floor_le_target)
  · exact Or.inr hr

/-- Conditional exactness with 36 global Canonical37 leaves and the seven
remaining local Raw44 child Covers. This is a genuine 37-to-36 quotient
graft, not a claim that those outstanding Covers have already been proved. -/
theorem conditional_exact_at_champion
    (hp47 : Cover (WeightedBound 6766859) p47)
    (hPending7 : ∀ v ∈ BB6.Agent16Raw44TopJoinB10LB.pending,
      Cover (WeightedBound target)
        (BB6.Agent16Raw44Top.child (some v)))
    (hLeaves : ∀ e ∈ roster36,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    BB6.Coverage.ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster
    (Nat.le_trans (by decide : 6 ≤ 6766859) floor_le_target)
    (Nat.le_refl target)
    (conditional_sound hp47 hPending7) hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

#print axioms raw44_occurs_once
#print axioms count36
#print axioms raw44_removed
#print axioms conditional_sound
#print axioms conditional_exact_at_champion

end BB6.Agent16Raw44Canonical36FromSeven
