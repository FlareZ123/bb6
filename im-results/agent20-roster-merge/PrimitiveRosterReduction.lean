import PrimitiveForestPart01
import PrimitiveForestPart02
import PrimitiveForestPart03
import PrimitiveForestPart04
import PrimitiveForestPart05
import PrimitiveForestPart06
import PrimitiveForestPart07
import PrimitiveForestPart08
import PrimitiveForestPart09
import PrimitiveForestPart10
import PrimitiveForestPart11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

/-- Exact occurrence list from the pinned 515-group roster after excluding
    its nine pending groups. Duplicate literals are intentionally retained
    in the list, but never create additional logical obligations. -/
def groups : List (GroupReduction weightedP) := part01 ++ part02 ++ part03 ++ part04 ++ part05 ++ part06 ++ part07 ++ part08 ++ part09 ++ part10 ++ part11

def originalRoster : List String := original weightedP groups
def selectedRoster : List String := selected weightedP groups

theorem original_count : originalRoster.length = 1073 := by decide
theorem selected_count : selectedRoster.length = 865 := by decide

/-- An all-B bound on the selected literals proves the same bound on every
    original live literal. Every eliminated occurrence has a concrete
    transfer theorem, used in an acyclic derivation from selected roots. -/
theorem WeightedRosterReduction (B : Nat)
    (h : BoundedList weightedP B selectedRoster) :
    BoundedList weightedP B originalRoster := reduce weightedP groups B h

#print axioms WeightedRosterReduction
#print axioms original_count
#print axioms selected_count

end BB6.RosterPrimitive
