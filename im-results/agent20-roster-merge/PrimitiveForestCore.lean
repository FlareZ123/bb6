import RosterWeightedShortEdges
import RosterWeightedChangedDoms
import RosterWeightedGroup6
import RosterWeightedLongEdges
import RosterWeightedGroup192
import RosterWeightedGroup205
import Group52Witness
import ProofRosterReduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

/-- The source-level weighted blank-root bound for a literal. -/
def weightedP (B : Nat) (s : String) : Prop :=
  WeightedBound B (toAgent8Machine (literal s))

/-- Membership checking avoids the opaque string order used by mergeSort.
    Multiplicities remain in the original/selected lists; the theorem only
    needs membership of every original literal in the expansion. -/
def byEdgesChecked (P : Bound) (xs ys : List String) (es : List (Edge P))
    (he : xs.all (fun s => (expand P ys es).contains s) = true) :
    GroupReduction P where
  original := xs
  selected := ys
  sound := by
    intro B h s hs
    apply expand_sound P B ys es h s
    exact List.contains_iff_mem.mp (List.all_eq_true.mp he s hs)

end BB6.RosterPrimitive
