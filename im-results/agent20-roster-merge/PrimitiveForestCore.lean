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

end BB6.RosterPrimitive
