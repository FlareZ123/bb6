import Raw112Canonical38AfterRaw39
import RootSiblingFirstHole
import CanonicalRosterRefinement

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in

namespace BB6.Agent47Canonical38RootSiblingRefinement
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47RootSiblingSweep
open BB6.Agent47CanonicalRefinement BB6.Agent47CanonicalFrontier
open BB6.Agent50TNFPilot

abbrev Entry := List Move × PartialMachine
noncomputable abbrev baseRoster : List Entry :=
  BB6.Agent10Raw112Canonical38AfterRaw39.roster38

/-- Replacement entries are relative to the matched root-sibling parent;
    graftRoster appends these one-move addresses to the existing roster path. -/
def siblingReplacement (parent : Move) : List Entry :=
  (rootSiblingOpenMoves parent).map fun child =>
    ([child], rootSiblingChild parent child)

/-- The 7014 local first-hole cut is monotonically lifted to the canonical
    frontier's 6,766,859 weighted threshold. -/
theorem siblingLocalSound (parent : Move) (hp : parent ∈ rootLevelMoves) :
    ∀ m, compatible (rootSiblingParent parent) m →
      WeightedBound 6766859 m ∨
        ∃ r ∈ siblingReplacement parent, compatible r.2 m := by
  intro m hm
  rcases rootSiblingParent_sound parent hp m hm with hb | ⟨child, hchild, hc⟩
  · exact Or.inl (by
      intro k d hk hd
      exact Nat.le_trans (hb k d hk hd) (by decide : 7014 ≤ 6766859))
  · have hmem : ([child], rootSiblingChild parent child) ∈ siblingReplacement parent := by
      unfold siblingReplacement
      exact List.mem_map.mpr ⟨child, hchild, rfl⟩
    exact Or.inr ⟨([child], rootSiblingChild parent child), hmem, hc⟩

/-- One quotient-aware graft step. The parent table is matched exactly, while
    the root-fixing quotient witness is transported by CanonicalRosterRefinement. -/
theorem graftStepSound (parent : Move) (hp : parent ∈ rootLevelMoves)
    {roster : List Entry}
    (hroot : ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ roster, TNFQuotientCompatible e.2 m) :
    ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ graftRoster (rootSiblingParent parent) (siblingReplacement parent) roster,
        TNFQuotientCompatible e.2 m := by
  exact graftRoster_sound (rootSiblingParent_root parent) hroot
    (siblingLocalSound parent hp)

/-- Apply the 19 certified first-hole parents to a quotient roster. Parents
    absent from the roster are harmless exact-table no-ops. -/
def graftAll (parents : List Move) (roster : List Entry) : List Entry :=
  match parents with
  | [] => roster
  | parent :: rest =>
      graftAll rest
        (graftRoster (rootSiblingParent parent) (siblingReplacement parent) roster)

theorem graftAllSound (parents : List Move)
    (hparents : ∀ p ∈ parents, p ∈ rootLevelMoves)
    {roster : List Entry}
    (hroot : ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ roster, TNFQuotientCompatible e.2 m) :
    ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ graftAll parents roster, TNFQuotientCompatible e.2 m := by
  induction parents generalizing roster with
  | nil =>
      simpa [graftAll] using hroot
  | cons parent rest ih =>
      have hp : parent ∈ rootLevelMoves := hparents parent (by simp)
      have hrest : ∀ p ∈ rest, p ∈ rootLevelMoves := by
        intro p hp'
        exact hparents p (by simp [hp'])
      have htail := graftStepSound parent hp hroot
      exact ih hrest htail

noncomputable def rosterRefined : List Entry :=
  graftAll rootLevelMoves baseRoster

/-- The current Canonical38 interface survives the seven exact root-sibling
    replacements. The 12 other certified root siblings simply do not match
    this roster and are retained unchanged. -/
theorem sound_integrated :
    ∀ m, compatible root m → WeightedBound 6766859 m ∨
      ∃ e ∈ rosterRefined, TNFQuotientCompatible e.2 m := by
  unfold rosterRefined
  exact graftAllSound rootLevelMoves (by intro p hp; exact hp)
    BB6.Agent10Raw112Canonical38AfterRaw39.sound_integrated

theorem weightedBound_mono_local {A B : Nat} (hAB : A ≤ B)
    {m : Machine} (h : WeightedBound A m) : WeightedBound B m := by
  intro k d hk hd
  exact Nat.le_trans (h k d hk hd) hAB

theorem sound_at {B : Nat} (hB : 6766859 ≤ B) :
    ∀ m, compatible root m → WeightedBound B m ∨
      ∃ e ∈ rosterRefined, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound_integrated m hm with hb | h
  · exact Or.inl (weightedBound_mono_local hB hb)
  · exact Or.inr h

/-- The refined Canonical38 frontier remains a sufficient exactness condition:
    only weighted covers for its 164 residual entries remain to be supplied. -/
theorem exact_at_champion_score
    (hLeaves : ∀ e ∈ rosterRefined,
      Cover (WeightedBound (proposedTM63Moves + 7)) e.2) :
    ExactBB6 (proposedTM63Moves + 7) :=
  exact_from_quotient_roster (by omega)
    BB6.Agent38ChampionThreshold.champion_score_ge_6766859
    sound_integrated hLeaves
    BB6Coverage.Agent48DirectRoot.champion_raw_witness

/-- Exact finite slot enumeration used for completion-mass accounting. -/
def allSlots : List (State × Bool) :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),
   (3,false),(3,true),(4,false),(4,true),(5,false),(5,true)]

def holeCount (p : PartialMachine) : Nat :=
  (allSlots.filter fun s => p s = none).length

def completionMass (roster : List Entry) : Nat :=
  (roster.map fun e => 25 ^ (holeCount e.2)).sum

def matchedParentEntries : List Entry :=
  baseRoster.filter fun e =>
    rootLevelMoves.any fun parent => sameTable e.2 (rootSiblingParent parent)

def liveRootParents : List Move := rootLevelMoves.take 7

def liveParentMatches : List Move :=
  rootLevelMoves.filter fun parent =>
    baseRoster.any fun e => sameTable e.2 (rootSiblingParent parent)

theorem liveParentMatches_eq : liveParentMatches = liveRootParents := by decide

theorem matchedParentAddress_exact (e : Entry) (he : e ∈ matchedParentEntries) :
    ∃ parent ∈ liveRootParents,
      e.1 = [parent] ∧ sameTable e.2 (rootSiblingParent parent) = true := by
  decide

def liveOpenChildCount : Nat :=
  (liveRootParents.map fun parent => (rootSiblingOpenMoves parent).length).sum

def liveClosedOrdinaryCount : Nat :=
  allMoves.length * liveRootParents.length - liveOpenChildCount

theorem liveRootParents_count : liveRootParents.length = 7 := by decide

theorem liveOpenChildCount_eq : liveOpenChildCount = 133 := by decide

theorem liveClosedOrdinaryCount_eq : liveClosedOrdinaryCount = 35 := by decide

theorem matchedParentEntries_count : matchedParentEntries.length = 7 := by decide

theorem rosterRefined_count : rosterRefined.length = 164 := by decide

/-- Exact global mass accounting for the seven root-sibling parents that
    occur in Canonical38: 133 open ordinary children, 35 closed ordinary
    children, and seven halt children. -/
theorem liveParentMassPartition :
    liveOpenChildCount * 25^9 +
      liveClosedOrdinaryCount * 25^9 +
      liveRootParents.length * 25^9 =
      liveRootParents.length * 25^10 := by
  rw [liveOpenChildCount_eq, liveClosedOrdinaryCount_eq, liveRootParents_count]
  decide

theorem completionMass_base : completionMass baseRoster = 703210449218750 := by
  decide

theorem completionMass_refined : completionMass rosterRefined = 542993164062500 := by
  decide

/-- The certified graft removes exactly 42 * 25^9 completions from the
    unresolved Canonical38 mass, while preserving an exhaustive roster. -/
theorem completionMass_delta :
    completionMass baseRoster - completionMass rosterRefined = 42 * 25^9 := by
  decide

#print axioms siblingLocalSound
#print axioms graftStepSound
#print axioms graftAllSound
#print axioms sound_integrated
#print axioms rosterRefined_count
#print axioms completionMass_delta

end BB6.Agent47Canonical38RootSiblingRefinement
