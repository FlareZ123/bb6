import Raw0F344Canonical
import E0ZeroREComplete
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw0CanonicalE0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot BB6.Agent1Raw133
open BB6.Agent34F344Canonical (p0 p4 B root support nohalt F1Bound)

def layer3 (leaf : Cut) : Cut :=
  .split 5 (4,false) (byCutMove [
    .closed (.cycle 0 6 false (1)), .closed (.cycle 0 7 false (1)), .closed (.cycle 3 3 false (1)), .closed (.cycle 4 2 false (0)), .closed (.cycle 5 1 false (-1)), .unresolved,
    .unresolved, .unresolved, .unresolved, .unresolved,
    .bounded BB6.Agent34E0ZRE.parent 7014 BB6.Agent50E0ZREComplete.complete, .unresolved,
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


def openF1Cut : Cut := layer0 .unresolved

theorem open_checked : check B p0 2 openF1Cut = true := by decide +kernel
theorem open_count : (residuals p0 2 openF1Cut).length = 32 := by rfl
theorem open_sound : ∀ m, compatible p0 m →
    WeightedBound B m ∨
      ∃ e ∈ residuals p0 2 openF1Cut, TNFQuotientCompatible e.2 m := by
  intro m hm
  exact sound B p0 2 openF1Cut (by decide) support root nohalt open_checked m
    (compatible_quotient_of_compatible _ _ hm)

/-- Separately accepted E0=0RE and the remaining F1 bound are disjoint. -/
def closedF1Cut (h : F1Bound) : Cut := layer0 (.bounded p4 B h)
theorem closed_checked (h : F1Bound) : check B p0 2 (closedF1Cut h) = true := by rfl
theorem closed_count (h : F1Bound) : (residuals p0 2 (closedF1Cut h)).length = 31 := by rfl
theorem closed_sound (h : F1Bound) : ∀ m, compatible p0 m →
    WeightedBound B m ∨
      ∃ e ∈ residuals p0 2 (closedF1Cut h), TNFQuotientCompatible e.2 m := by
  intro m hm
  exact sound B p0 2 (closedF1Cut h) (by decide) support root nohalt (closed_checked h) m
    (compatible_quotient_of_compatible _ _ hm)

#print axioms open_checked
#print axioms open_count
#print axioms open_sound
#print axioms closed_checked
#print axioms closed_count
#print axioms closed_sound
end BB6.Agent50Raw0CanonicalE0
