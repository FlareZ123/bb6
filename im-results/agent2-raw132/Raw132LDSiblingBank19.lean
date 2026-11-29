import Raw132LDSiblingBank
import Raw132LD758
import Raw132LD13256
import Raw132LD1684

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDSiblingBank19

open BB6Coverage BB6.Agent46CanonicalCut

/-- Exact labels in the E0=1LD residual bank after adding Agent34's three
    independently developed LD Covers to the existing 16-cover bank. -/
def residualLabels19 : List String :=
  BB6.Agent47Raw132LDSiblingBank.residualLabels ++
    ["1LF/1684", "1RE/758", "1RE/13256"]

/-- The frozen 20-cylinder census has only 1RE/1759 left outside this bank. -/
def residualLabels20 : List String :=
  residualLabels19 ++ ["1RE/1759"]

theorem residualLabels19_nodup_Bank19 : residualLabels19.Nodup := by decide
theorem residualLabels19_length_Bank19 : residualLabels19.length = 19 := by decide
theorem residualLabels20_nodup_Bank19 : residualLabels20.Nodup := by decide
theorem residualLabels20_length_Bank19 : residualLabels20.length = 20 := by decide

/-- The 16 previously assembled exact Covers, re-exported under this root. -/
theorem cover_21Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_21Bank
theorem cover_44Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_44Bank
theorem cover_805Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_805Bank
theorem cover_2009Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_2009Bank
theorem cover_2529Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_2529Bank
theorem cover_2605Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_2605Bank
theorem cover_2712Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_2712Bank
theorem cover_3542Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_3542Bank
theorem cover_4516Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_4516Bank
theorem cover_4517Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_4517Bank
theorem cover_4518Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_4518Bank
theorem cover_4929Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_4929Bank
theorem cover_7232Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_7232Bank
theorem cover_11861Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_11861Bank
theorem cover_10147Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_10147Bank
theorem cover_14341Bank19 := BB6.Agent47Raw132LDSiblingBank.cover_14341Bank

/-- Agent34's exact 1LF/1684 residual. -/
theorem cover_1684Bank19 := BB6Coverage.Agent34Raw132LD1684.cover

/-- Agent34's exact 1RE/758 residual. -/
theorem cover_758Bank19 := BB6Coverage.Agent34Raw132LD758.cover

/-- Agent34's exact 1RE/13256 residual. -/
theorem cover_13256Bank19 := BB6Coverage.Agent34Raw132LD13256.cover

/-- The 19-cover package at arbitrary weighted bound B. -/
structure Covers19 (B : Nat) : Prop where
  previous : BB6.Agent47Raw132LDSiblingBank.Covers B
  c1684 : Cover (WeightedBound B) BB6Coverage.Agent34Raw132LD1684.table
  c758 : Cover (WeightedBound B) BB6Coverage.Agent34Raw132LD758.table
  c13256 : Cover (WeightedBound B) BB6Coverage.Agent34Raw132LD13256.table

theorem covers_Bank19 (B : Nat) : Covers19 B :=
  ⟨BB6.Agent47Raw132LDSiblingBank.covers_Bank B,
    cover_1684Bank19 B, cover_758Bank19 B, cover_13256Bank19 B⟩

#print axioms residualLabels19_nodup_Bank19
#print axioms residualLabels19_length_Bank19
#print axioms residualLabels20_nodup_Bank19
#print axioms residualLabels20_length_Bank19
#print axioms cover_21Bank19
#print axioms cover_44Bank19
#print axioms cover_805Bank19
#print axioms cover_2009Bank19
#print axioms cover_2529Bank19
#print axioms cover_2605Bank19
#print axioms cover_2712Bank19
#print axioms cover_3542Bank19
#print axioms cover_4516Bank19
#print axioms cover_4517Bank19
#print axioms cover_4518Bank19
#print axioms cover_4929Bank19
#print axioms cover_7232Bank19
#print axioms cover_11861Bank19
#print axioms cover_10147Bank19
#print axioms cover_14341Bank19
#print axioms cover_1684Bank19
#print axioms cover_758Bank19
#print axioms cover_13256Bank19
#print axioms covers_Bank19

end BB6.Agent2Raw132LDSiblingBank19
