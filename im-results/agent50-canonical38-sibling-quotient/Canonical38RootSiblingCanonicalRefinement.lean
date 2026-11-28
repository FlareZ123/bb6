import Canonical38RootSiblingRefinement
import CanonicalFrontier
import CanonicalRosterRefinement
import WeightedTNFCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Canonical38SiblingQuotient

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent31FourHoleFrontier
open BB6.Agent31FourHoleRoster
open BB6.Agent47RootSiblingSweep
open BB6.Agent47CanonicalFrontier
open BB6.Agent47CanonicalRefinement
open BB6.Agent47Canonical38RootSiblingRefinement
open BB6.Agent50TNFPilot

abbrev Entry := List Move × PartialMachine

noncomputable abbrev baseRoster : List Entry :=
  BB6.Agent10Raw112Canonical38AfterRaw39.roster38

/-- After the B0 parent move, the next state is already introduced. -/
def siblingCut (parent : Move) : Nat :=
  max 2 (parent.next.val + 1)

/-- The first transition of the root cylinder reaches the B0 hole. -/
def rootAfterOne : Config :=
  (knownRun BB6.Agent50TNFPilot.root 1).getD blank

theorem rootAfterOne_run :
    knownRun BB6.Agent50TNFPilot.root 1 = some rootAfterOne := by
  decide

theorem rootAfterOne_slot :
    readSlot rootAfterOne = (1, false) := by
  decide

theorem rootAfterOne_hole :
    BB6.Agent50TNFPilot.root (readSlot rootAfterOne) = none := by
  decide

/-- The root-sibling parent is an authentic one-step descendant of the
    first-one root, so it can be used by RootedFrontier. -/
def rootSiblingParentPath (parent : Move) :
    RawRootPath (rootSiblingParent parent) := by
  have hpath : RawRootPath
      (refine BB6.Agent50TNFPilot.root (readSlot rootAfterOne) (some parent)) :=
    RawRootPath.step (mv := parent) RawRootPath.root
      rootAfterOne_run rootAfterOne_hole
  simpa [rootSiblingParent, rootAfterOne_slot] using hpath

/-- Extending the first-one support by the exact B0 parent move gives the
    correct TNF cut for the next first-hole query. -/
theorem rootSiblingParent_support (parent : Move) :
    TNFSupport (rootSiblingParent parent) (siblingCut parent) := by
  have hroot : TNFSupport BB6.Agent50TNFPilot.root 2 := by
    simpa [BB6.Agent50TNFPilot.root] using firstOneCylinder_tnf_support
  have hle : 2 ≤ siblingCut parent := Nat.le_max_left _ _
  have hslot : (1 : Fin 6).val < siblingCut parent := by
    exact Nat.lt_of_lt_of_le (by decide : (1 : Nat) < 2) hle
  have hmv : parent.next.val < siblingCut parent := by
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_max_right 2 (parent.next.val + 1))
  simpa [rootSiblingParent, siblingCut] using
    refine_support BB6.Agent50TNFPilot.root (1, false) parent 2
      (siblingCut parent) hroot hle hslot hmv

/-- Every six-state partial table has the trivial six-label support bound. -/
theorem allStatesSupport (p : PartialMachine) : TNFSupport p 6 := by
  intro s t hs
  refine ⟨s.1.isLt, ?_⟩
  intro mv hm
  cases t with
  | none => simp at hm
  | some mv' =>
      have heq : mv' = mv := Option.some.inj hm
      subst mv'
      exact mv.next.isLt

theorem rootSiblingChild_root (parent child : Move)
    (hp : parent ∈ rootLevelMoves) :
    rootSiblingChild parent child initialSlot =
      some (some ⟨true, true, 1⟩) := by
  unfold rootSiblingChild
  exact refine_preserves_firstOne (rootSiblingParent parent)
    (readSlot (rootSiblingAfterTwo parent)) (some child)
    (rootSiblingFirstHole parent hp) (rootSiblingParent_root parent)

theorem rootSiblingChild_nohalt (parent child : Move) :
    weightedTNFNoAssignedHalt (rootSiblingChild parent child) := by
  have hroot : weightedTNFNoAssignedHalt BB6.Agent50TNFPilot.root := by
    decide
  have hparent : weightedTNFNoAssignedHalt (rootSiblingParent parent) := by
    simpa [rootSiblingParent] using
      weightedTNFNoAssignedHalt_refine BB6.Agent50TNFPilot.root
        (1, false) parent hroot
  simpa [rootSiblingChild] using
    weightedTNFNoAssignedHalt_refine (rootSiblingParent parent)
      (readSlot (rootSiblingAfterTwo parent)) child hparent

/-- A one-level proof-carrying first-hole tree. Existing lasso/side witnesses
    become genuine nonhalting TNF certificates; every other child is retained
    as an explicit residual. The halt child is charged at the original 7014
    local bound, then monotonically lifted to the Canonical38 floor. -/
noncomputable def rootSiblingFrontier (parent : Move)
    (hp : parent ∈ rootLevelMoves) :
    RootedFrontier 6766859 (rootSiblingParent parent) :=
  RootedFrontier.expand
    (rootSiblingParentPath parent)
    (rootSiblingKnownRunTwo parent)
    (rootSiblingFirstHole parent hp)
    (by
      intro d hd
      exact Nat.le_trans (rootSiblingHaltWeight parent hp d hd) (by decide))
    (fun child =>
      if hclosed : rootSiblingIsClosed parent child = true then
        RootedFrontier.closed
          (RawRootPath.step (mv := child) (rootSiblingParentPath parent)
            (rootSiblingKnownRunTwo parent) (rootSiblingFirstHole parent hp))
          (WeightedTNFCertificate.nonhalt
            (rootSiblingChild_root parent child hp)
            (allStatesSupport (rootSiblingChild parent child))
            (rootSiblingChild_nohalt parent child)
            (rootSiblingIsClosed_sound parent child hclosed))
      else
        RootedFrontier.residual
          (RawRootPath.step (mv := child) (rootSiblingParentPath parent)
            (rootSiblingKnownRunTwo parent) (rootSiblingFirstHole parent hp)))

/-- The tree's residual leaves are exactly the 24-way sweep's open children. -/
theorem rootSiblingFrontier_residuals_eq (parent : Move)
    (hp : parent ∈ rootLevelMoves) :
    residuals (rootSiblingFrontier parent hp) = siblingReplacement parent := by
  simp [rootSiblingFrontier, residuals, siblingReplacement,
    rootSiblingOpenMoves, rootSiblingChild]

/-- Keep only child addresses canonical under state-introduction renaming.
    The local cut is the number of states already introduced by the parent. -/
def canonicalSiblingReplacement (parent : Move) : List Entry :=
  (siblingReplacement parent).filter fun e =>
    canonicalAddress (siblingCut parent) e.1

/-- Quotient soundness for one root-sibling parent. The generic TNF quotient
    frontier identifies every noncanonical fresh-state label with the least
    unused label, so only canonical open children need remain. -/
theorem canonicalSiblingLocalSound (parent : Move)
    (hp : parent ∈ rootLevelMoves) :
    ∀ m, compatible (rootSiblingParent parent) m →
      WeightedBound 6766859 m ∨
        ∃ r ∈ canonicalSiblingReplacement parent,
          TNFQuotientCompatible r.2 m := by
  intro m hm
  rcases quotientFrontier_sound 6766859 (siblingCut parent)
      (rootSiblingParent parent) (rootSiblingFrontier parent hp)
      (by omega) (rootSiblingParent_support parent) m
      (compatible_quotient hm) with hb | ⟨address, q, hopen, hcan, hq⟩
  · exact Or.inl hb
  · have hmem : (address, q) ∈ residuals (rootSiblingFrontier parent hp) :=
      OpenLeaf.mem_residuals hopen
    rw [rootSiblingFrontier_residuals_eq parent hp] at hmem
    exact Or.inr ⟨(address, q),
      List.mem_filter.mpr ⟨hmem, hcan⟩, hq⟩

/-- Compose two root-fixing quotient witnesses across a roster graft. This
    is the quotient-valued analogue of CanonicalRosterRefinement.graftRoster_sound. -/
theorem graftRoster_quotient_sound {B : Nat} {root p : PartialMachine}
    {replacement roster : List Entry}
    (hp : p initialSlot = some (some ⟨true, true, 1⟩))
    (hroot : ∀ m, compatible root m → WeightedBound B m ∨
      ∃ e ∈ roster, TNFQuotientCompatible e.2 m)
    (hlocal : ∀ m, compatible p m → WeightedBound B m ∨
      ∃ r ∈ replacement, TNFQuotientCompatible r.2 m) :
    ∀ m, compatible root m → WeightedBound B m ∨
      ∃ e ∈ graftRoster p replacement roster, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases hroot m hm with hb | ⟨e, he, perm, hfix, hcomp⟩
  · exact Or.inl hb
  · by_cases hmatch : sameTable e.2 p = true
    · have heq := sameTable_sound hmatch
      have hc : compatible p (renameTable perm m) := heq ▸ hcomp
      rcases hlocal (renameTable perm m) hc with hb | ⟨r, hr, perm2, hfix2, hcomp2⟩
      · have hz := firstOne_terminal p hp _ hc
        exact Or.inl (weighted_rename_back B perm m hfix
          ((zeroNext_none_rename_iff perm m hfix).mp hz) hb)
      · have hfix' : (composeStatePerm perm2 perm).forward 0 = 0 := by
          simp [composeStatePerm, hfix, hfix2]
        have hcomp' :
            compatible r.2 (renameTable (composeStatePerm perm2 perm) m) := by
          rw [renameTable_comp]
          exact hcomp2
        refine Or.inr ⟨(e.1 ++ r.1, r.2),
          List.mem_flatMap.mpr ⟨e, he, ?_⟩,
          composeStatePerm perm2 perm, hfix', hcomp'⟩
        simp only [graftEntry, hmatch, ite_true]
        exact List.mem_map.mpr ⟨r, hr, rfl⟩
    · exact Or.inr ⟨e,
        List.mem_flatMap.mpr ⟨e, he, by simp [graftEntry, hmatch]⟩,
        perm, hfix, hcomp⟩

/-- Apply the canonical quotient replacement at every certified parent. -/
def canonicalGraftAll (parents : List Move) (roster : List Entry) : List Entry :=
  match parents with
  | [] => roster
  | parent :: rest =>
      canonicalGraftAll rest
        (graftRoster (rootSiblingParent parent)
          (canonicalSiblingReplacement parent) roster)

noncomputable def canonicalRoster : List Entry :=
  canonicalGraftAll rootLevelMoves baseRoster

theorem canonicalGraftAllSound (parents : List Move)
    (hparents : ∀ p ∈ parents, p ∈ rootLevelMoves)
    {roster : List Entry}
    (hroot : ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ roster, TNFQuotientCompatible e.2 m) :
    ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ canonicalGraftAll parents roster, TNFQuotientCompatible e.2 m := by
  induction parents generalizing roster with
  | nil =>
      simpa [canonicalGraftAll] using hroot
  | cons parent rest ih =>
      have hp : parent ∈ rootLevelMoves := hparents parent (by simp)
      have hrest : ∀ p ∈ rest, p ∈ rootLevelMoves := by
        intro p hp'
        exact hparents p (by simp [hp'])
      have htail := graftRoster_quotient_sound
        (rootSiblingParent_root parent) hroot
        (canonicalSiblingLocalSound parent hp)
      exact ih hrest htail

theorem canonicalRoster_sound :
    ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ canonicalRoster, TNFQuotientCompatible e.2 m := by
  unfold canonicalRoster
  exact canonicalGraftAllSound rootLevelMoves
    (by intro p hp; exact hp)
    BB6.Agent10Raw112Canonical38AfterRaw39.sound_integrated

theorem canonicalSiblingReplacementCount :
    (liveRootParents.map fun parent =>
      (canonicalSiblingReplacement parent).length).sum = 61 := by
  decide

theorem canonicalRoster_count : canonicalRoster.length = 92 := by
  decide

theorem rawToCanonicalRoster_reduction :
    rosterRefined.length - canonicalRoster.length = 72 := by
  rw [rosterRefined_count, canonicalRoster_count]
  decide

/-- Only the 92 quotient-canonical residual entries now need weighted Covers
    to finish the same exact BB(6) upper-bound reduction. -/
theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ canonicalRoster,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    canonicalRoster_sound hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness


/-- Per-parent counts of quotient-canonical open children, in liveRootParents order. -/
theorem canonicalSiblingReplacementCounts :
    (liveRootParents.map fun parent =>
      (canonicalSiblingReplacement parent).length) = [5, 9, 5, 7, 12, 8, 15] := by
  decide

/-- Base-roster entries which match none of the 19 root-sibling parent tables. -/
def unmatchedBaseRoster : List Entry :=
  baseRoster.filter fun e =>
    rootLevelMoves.all fun parent =>
      sameTable e.2 (rootSiblingParent parent) == false

theorem unmatchedBaseRoster_count : unmatchedBaseRoster.length = 31 := by
  decide

/-- A roster entry unmatched by every parent is preserved by every graft. -/
theorem canonicalGraftAll_retains_unmatched
    (parents : List Move) (roster : List Entry) (e : Entry)
    (he : e ∈ roster)
    (hnever : ∀ p ∈ parents,
      sameTable e.2 (rootSiblingParent p) = false) :
    e ∈ canonicalGraftAll parents roster := by
  induction parents generalizing roster he hnever with
  | nil =>
      simpa [canonicalGraftAll] using he
  | cons parent rest ih =>
      have hparent : sameTable e.2 (rootSiblingParent parent) = false :=
        hnever parent (by simp)
      have hrest : ∀ p ∈ rest,
          sameTable e.2 (rootSiblingParent p) = false := by
        intro p hp
        exact hnever p (by simp [hp])
      have he' : e ∈ graftRoster (rootSiblingParent parent)
          (canonicalSiblingReplacement parent) roster := by
        unfold graftRoster
        apply List.mem_flatMap.mpr
        refine ⟨e, he, ?_⟩
        simp [graftEntry, hparent]
      exact ih _ he' hrest

/-- Exactly 31 unmatched base entries survive unchanged in the 92-entry roster. -/
theorem unmatchedBaseRoster_retained :
    ∀ e ∈ unmatchedBaseRoster, e ∈ canonicalRoster := by
  intro e he
  have hmem := List.mem_filter.mp he
  have hbase : e ∈ baseRoster := hmem.1
  have hall :
      rootLevelMoves.all
        (fun parent => sameTable e.2 (rootSiblingParent parent) == false) = true := by
    simpa [unmatchedBaseRoster] using hmem.2
  have hnever : ∀ p ∈ rootLevelMoves,
      sameTable e.2 (rootSiblingParent p) = false := by
    intro p hp
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  simpa [canonicalRoster] using
    canonicalGraftAll_retains_unmatched rootLevelMoves baseRoster e hbase hnever

#print axioms rootSiblingFrontier_residuals_eq
#print axioms canonicalSiblingLocalSound
#print axioms graftRoster_quotient_sound
#print axioms canonicalGraftAllSound
#print axioms canonicalRoster_sound
#print axioms canonicalSiblingReplacementCounts
#print axioms unmatchedBaseRoster_count
#print axioms canonicalGraftAll_retains_unmatched
#print axioms unmatchedBaseRoster_retained
#print axioms canonicalSiblingReplacementCount
#print axioms canonicalRoster_count
#print axioms rawToCanonicalRoster_reduction
#print axioms exact_at_champion_score

end BB6.Agent50Canonical38SiblingQuotient
