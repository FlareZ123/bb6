import PrimitiveRosterReduction
import MacroRosterReduction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterCombined

open BB6.ProofRosterReduction
open BB6.RosterPrimitive (weightedP)

/-- The two checked forests share exactly the same ordered intermediate roster,
including repeated literal occurrences. -/
theorem middle_eq :
    BB6.RosterPrimitive.selectedRoster = BB6.RosterMacro.originalRoster := by
  decide

def originalRoster : List String := BB6.RosterPrimitive.originalRoster
def selectedRoster : List String := BB6.RosterMacro.selectedRoster

theorem original_count : originalRoster.length = 1073 :=
  BB6.RosterPrimitive.original_count

theorem selected_count : selectedRoster.length = 684 :=
  BB6.RosterMacro.selected_count

/-- Composes 208 rooted primitive transfers and 181 checked local macro
transfers with exact literal interface equality. A bound on the 684 selected
occurrences implies the same weighted bound on all 1073 live occurrences. -/
theorem WeightedRosterReduction (B : Nat)
    (h : BoundedList weightedP B selectedRoster) :
    BoundedList weightedP B originalRoster := by
  have hm : BoundedList weightedP B BB6.RosterMacro.originalRoster :=
    BB6.RosterMacro.WeightedRosterReduction B h
  rw [← middle_eq] at hm
  exact BB6.RosterPrimitive.WeightedRosterReduction B hm

#print axioms middle_eq
#print axioms WeightedRosterReduction
#print axioms original_count
#print axioms selected_count
end BB6.RosterCombined
