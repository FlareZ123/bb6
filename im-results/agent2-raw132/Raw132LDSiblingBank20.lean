import Raw132LDSiblingBank19
import Raw132LD1759Growth

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDSiblingBank20

open BB6Coverage BB6.Agent46CanonicalCut

/-- The exact frozen 20-cylinder residual roster from E0=1LD. -/
def residualLabels20 : List String :=
  BB6.Agent2Raw132LDSiblingBank19.residualLabels20

theorem residualLabels20_nodup_Bank20 :
    residualLabels20.Nodup :=
  BB6.Agent2Raw132LDSiblingBank19.residualLabels20_nodup_Bank19

theorem residualLabels20_length_Bank20 :
    residualLabels20.length = 20 :=
  BB6.Agent2Raw132LDSiblingBank19.residualLabels20_length_Bank19

/-- Re-export every member of the 19-cover residual package. -/
theorem cover_21Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_21Bank19
theorem cover_44Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_44Bank19
theorem cover_805Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_805Bank19
theorem cover_2009Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_2009Bank19
theorem cover_2529Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_2529Bank19
theorem cover_2605Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_2605Bank19
theorem cover_2712Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_2712Bank19
theorem cover_3542Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_3542Bank19
theorem cover_4516Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_4516Bank19
theorem cover_4517Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_4517Bank19
theorem cover_4518Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_4518Bank19
theorem cover_4929Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_4929Bank19
theorem cover_7232Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_7232Bank19
theorem cover_11861Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_11861Bank19
theorem cover_10147Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_10147Bank19
theorem cover_14341Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_14341Bank19
theorem cover_1684Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_1684Bank19
theorem cover_758Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_758Bank19
theorem cover_13256Bank20 := BB6.Agent2Raw132LDSiblingBank19.cover_13256Bank19

/-- Agent10's source-accepted universal double-counter Cover for 1RE/1759. -/
theorem cover_1759Bank20 := BB6.Agent10Raw132LD1759Growth.cover

/-- All twenty hard residual cylinders now have arbitrary-B Covers. This is
    the residual bank, not yet the full E0=1LD child Cover: the NGram/run42
    discovery leaves in the ten E1 siblings still need their packed join. -/
structure Covers20 (B : Nat) : Prop where
  previous : BB6.Agent2Raw132LDSiblingBank19.Covers19 B
  c1759 : Cover (WeightedBound B)
    (FAR.fromCodes [7,12,11,11,13,23,17,2,14,19,0,24])

theorem covers_Bank20 (B : Nat) : Covers20 B :=
  ⟨BB6.Agent2Raw132LDSiblingBank19.covers_Bank19 B, cover_1759Bank20 B⟩

#print axioms residualLabels20_nodup_Bank20
#print axioms residualLabels20_length_Bank20
#print axioms cover_21Bank20
#print axioms cover_44Bank20
#print axioms cover_805Bank20
#print axioms cover_2009Bank20
#print axioms cover_2529Bank20
#print axioms cover_2605Bank20
#print axioms cover_2712Bank20
#print axioms cover_3542Bank20
#print axioms cover_4516Bank20
#print axioms cover_4517Bank20
#print axioms cover_4518Bank20
#print axioms cover_4929Bank20
#print axioms cover_7232Bank20
#print axioms cover_11861Bank20
#print axioms cover_10147Bank20
#print axioms cover_14341Bank20
#print axioms cover_1684Bank20
#print axioms cover_758Bank20
#print axioms cover_13256Bank20
#print axioms cover_1759Bank20
#print axioms covers_Bank20

end BB6.Agent2Raw132LDSiblingBank20
