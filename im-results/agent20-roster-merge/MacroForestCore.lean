import MacroWeighted
import ProofRosterReduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

def weightedP (B : Nat) (s : String) : Prop := WeightedBound B (toAgent8Machine (literal s))

/-- Kernel-decidable membership coverage avoids String ordering opacity.
A GroupReduction needs coverage of every original occurrence's literal;
multiplicity is retained in the roster lists and counts. -/
def byEdges (P : Bound) (original selected : List String) (edges : List (Edge P))
    (he : original.all (fun s => (expand P selected edges).contains s) = true) :
    GroupReduction P where
  original := original
  selected := selected
  sound := by
    intro B h s hs
    apply expand_sound P B selected edges h s
    exact List.contains_iff_mem.mp (List.all_eq_true.mp he s hs)

end BB6.RosterMacro
