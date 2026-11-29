import Raw132LDHardCovers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent47Raw132LD1759Hub

open BB6Coverage BB6.Agent20Raw132

/-- Exact 1RE/1759 one-hole partial machine from LD-residuals.tsv. -/
def table : PartialMachine :=
  FAR.fromCodes [7,12,11,11,13,23,17,2,14,19,0,24]

/-- F scans a blank cell to the right of a contiguous block of ones. -/
def hub (n : Nat) : Z0 :=
  ⟨5, false :: List.replicate (2*n+5) true, []⟩

def initial : Z0 := ⟨0, [], []⟩

/-- The blank-tape run reaches the first stable F hub after 41 steps. -/
theorem blank_to_hub1Hub :
    run0 table 41 initial = some (hub 1) := by decide

/-- First observed hub expansion: 7 ones become 9. -/
theorem hub1_to_hub2Hub :
    run0 table 113 (hub 1) = some (hub 2) := by decide

/-- Second observed hub expansion: 9 ones become 11. -/
theorem hub2_to_hub3Hub :
    run0 table 215 (hub 2) = some (hub 3) := by decide

/-- Third observed hub expansion: 11 ones become 13. -/
theorem hub3_to_hub4Hub :
    run0 table 413 (hub 3) = some (hub 4) := by decide

#print axioms blank_to_hub1Hub
#print axioms hub1_to_hub2Hub
#print axioms hub2_to_hub3Hub
#print axioms hub3_to_hub4Hub

end BB6.Agent47Raw132LD1759Hub
