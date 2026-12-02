import Raw133Base
import Raw131Adapter
import FARCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent34F344Canonical
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot BB6.Agent1Raw133

/-- Exact Raw0 table, with only A0 and B0 assigned. -/
def p0 : PartialMachine := FAR.fromCodes [7,24,0,24,24,24,24,24,24,24,24,24]
/-- Exact six-hole F1 parent reached at step 6 on the selected F344 path. -/
def p4 : PartialMachine := FAR.fromCodes [7,9,0,24,14,24,18,24,23,24,24,24]

theorem root : p0 initialSlot = some (some ⟨true,true,1⟩) := rfl

theorem support : TNFSupport p0 2 := by
  intro s t h
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
  all_goals first
    | change none = some t at h; contradiction
    | change some (some (⟨true,true,1⟩ : Move)) = some t at h
      cases h
      exact ⟨by decide, fun mv he => by cases he; decide⟩
    | change some (some (⟨false,false,0⟩ : Move)) = some t at h
      cases h
      exact ⟨by decide, fun mv he => by cases he; decide⟩

theorem nohalt : weightedTNFNoAssignedHalt p0 := by
  intro s
  rcases s with ⟨q,a⟩
  unfold p0 FAR.fromCodes
  split
  next n h => split <;> simp

/-- Common score cap accommodates the 14413 late-hole obstruction in 1RF. -/
def B : Nat := 14413

def layer3 (leaf : Cut) : Cut :=
  .split 5 (4,false) (byCutMove [
    .closed (.cycle 0 6 false (1)), .closed (.cycle 0 7 false (1)), .closed (.cycle 3 3 false (1)), .closed (.cycle 4 2 false (0)), .closed (.cycle 5 1 false (-1)), .unresolved,
    .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
    .unresolved, .closed (.cycle 0 7 false (1)), .closed (.cycle 3 3 false (1)), .closed (.cycle 4 2 false (0)), .closed (.cycle 5 1 false (-1)), .unresolved,
    .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, leaf
  ])

def layer2 (leaf : Cut) : Cut :=
  .split 4 (3,false) (byCutMove [
    .closed (.cycle 0 5 false (1)), .closed (.cycle 0 6 false (1)), .closed (.cycle 3 2 false (1)), .closed (.cycle 4 1 false (0)), .unresolved, .unresolved,
    .closed (.cycle 2 3 true (0)), .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
    .unresolved, .closed (.cycle 0 6 false (1)), .closed (.cycle 3 2 false (1)), .closed (.cycle 4 1 false (0)), layer3 leaf, .unresolved,
    .closed (.cycle 2 3 true (0)), .unresolved, .unresolved, .unresolved, .unresolved, .unresolved
  ])

def layer1 (leaf : Cut) : Cut :=
  .split 3 (2,false) (byCutMove [
    .closed (.cycle 0 4 true (0)), .closed (.cycle 0 5 false (1)), .closed (.cycle 3 1 false (1)), .unresolved, .unresolved, .unresolved,
    .closed (.cycle 0 4 true (0)), .closed (.cycle 0 5 true (0)), .closed (.cycle 3 1 true (1)), .unresolved, .unresolved, .unresolved,
    .unresolved, .closed (.cycle 0 5 false (1)), .closed (.cycle 3 1 false (1)), layer2 leaf, .unresolved, .unresolved,
    .closed (.cycle 0 4 true (0)), .closed (.cycle 1 3 true (0)), .closed (.cycle 3 1 true (1)), .unresolved, .unresolved, .unresolved
  ])

def layer0 (leaf : Cut) : Cut :=
  .split 2 (0,true) (byCutMove [
    .closed (.cycle 0 3 false (1)), .closed (.cycle 0 4 false (1)), .unresolved, .unresolved, .unresolved, .unresolved,
    .closed (.cycle 0 3 true (0)), .closed (.cycle 0 4 true (0)), layer1 leaf, .unresolved, .unresolved, .unresolved,
    .unresolved, .closed (.cycle 0 4 false (1)), .unresolved, .unresolved, .unresolved, .unresolved,
    .closed (.cycle 0 3 true (0)), .closed (.cycle 1 2 true (0)), .unresolved, .unresolved, .unresolved, .unresolved
  ])

/-- Fresh-state quotient cut: canonical introduced-state counts are
    2, 3, 4, 5; only one new label is considered at each split. -/
def openCut : Cut := layer0 .unresolved

theorem open_checked : check B p0 2 openCut = true := by decide +kernel

theorem open_count : (residuals p0 2 openCut).length = 33 := by rfl

theorem open_sound : ∀ m, compatible p0 m →
    WeightedBound B m ∨
      ∃ e ∈ residuals p0 2 openCut, TNFQuotientCompatible e.2 m := by
  intro m hm
  exact sound B p0 2 openCut (by decide) support root nohalt open_checked m
    (compatible_quotient_of_compatible _ _ hm)

def F1Bound : Prop := ∀ m, compatible p4 m → WeightedBound B m

def closedF1Cut (h : F1Bound) : Cut := layer0 (.bounded p4 B h)

theorem closed_f1_checked (h : F1Bound) :
    check B p0 2 (closedF1Cut h) = true := by rfl

theorem closed_f1_count (h : F1Bound) :
    (residuals p0 2 (closedF1Cut h)).length = 32 := by rfl

theorem closed_f1_sound (h : F1Bound) :
    ∀ m, compatible p0 m →
      WeightedBound B m ∨
      ∃ e ∈ residuals p0 2 (closedF1Cut h), TNFQuotientCompatible e.2 m := by
  intro m hm
  exact sound B p0 2 (closedF1Cut h) (by decide) support root nohalt (closed_f1_checked h) m
    (compatible_quotient_of_compatible _ _ hm)

#print axioms open_checked
#print axioms open_count
#print axioms open_sound
#print axioms closed_f1_checked
#print axioms closed_f1_count
#print axioms closed_f1_sound
end BB6.Agent34F344Canonical
