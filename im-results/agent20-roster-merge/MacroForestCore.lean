import MacroWeighted
import ProofRosterReduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

def weightedP (B : Nat) (s : String) : Prop := WeightedBound B (toAgent8Machine (literal s))

end BB6.RosterMacro
