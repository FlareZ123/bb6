import Raw132LDHardCovers
import Raw132LDExactPair
import Raw132LD1759Hub
import Raw132RF805
import Raw132LA2605
import Raw132LAPair
import Raw132LD0LE3542Cover
import Raw132LDLF7232Cover
import Raw132LDLE
import Raw132RF

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent47Raw132LDSiblingBank

open BB6Coverage BB6.Agent46CanonicalCut

/-- The 16 exact residual cylinders from the Raw132 E0=1LD/E1 sibling
    frontier which now have arbitrary-bound Cover certificates. -/
def residualLabels : List String :=
  [ "0LE/3542", "0RF/805",
    "1LA/2529", "1LA/2605", "1LA/2712",
    "1LB/4929",
    "1LE/21", "1LE/44", "1LE/4516", "1LE/4517", "1LE/4518", "1LE/11861",
    "1LF/7232", "1RF/2009", "1LE/10147", "1LF/14341" ]

theorem residualLabels_nodup_Bank : residualLabels.Nodup := by decide
theorem residualLabels_length_Bank : residualLabels.length = 16 := by decide

/-- Re-export the eight exact table Covers assembled in Agent20's hard-cover adapter. -/
theorem cover_21Bank := BB6.Agent20Raw132LDHardCovers.cover_21
theorem cover_44Bank := BB6.Agent20Raw132LDHardCovers.cover_44
theorem cover_11861Bank := BB6.Agent20Raw132LDHardCovers.cover_11861
theorem cover_4516Bank := BB6.Agent20Raw132LDHardCovers.cover_4516
theorem cover_4517Bank := BB6.Agent20Raw132LDHardCovers.cover_4517
theorem cover_4518Bank := BB6.Agent20Raw132LDHardCovers.cover_4518
theorem cover_4929Bank := BB6.Agent20Raw132LDHardCovers.cover_4929
theorem cover_2009Bank := BB6.Agent20Raw132LDHardCovers.cover_2009

/-- Agent2's exact 0RF residual 805. -/
theorem cover_805Bank (B : Nat) :
    Cover (WeightedBound B) BB6.Agent2Raw132RF805.table := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (BB6.Agent2Raw132RF805.never m hm)

/-- Agent2's exact 1LA residual 2605. -/
theorem cover_2605Bank (B : Nat) :
    Cover (WeightedBound B) BB6.Agent2Raw132LA2605.table := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (BB6.Agent2Raw132LA2605.never m hm)

/-- Agent2's exact 1LA residuals 2529 and 2712. -/
theorem cover_2529Bank (B : Nat) :
    Cover (WeightedBound B) (BB6.Agent2Raw132LAPair.table false) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (BB6.Agent2Raw132LAPair.never false m hm)

theorem cover_2712Bank (B : Nat) :
    Cover (WeightedBound B) (BB6.Agent2Raw132LAPair.table true) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (BB6.Agent2Raw132LAPair.never true m hm)

/-- Agent2's corrected literal E1 sibling Covers (the previous pair encoded different tables). -/
theorem cover_10147Bank := BB6.Agent2Raw132LDExactPair.cover10147
theorem cover_14341Bank := BB6.Agent2Raw132LDExactPair.cover14341

/-- Agent31's two additional exact residual Covers. -/
theorem cover_3542Bank := BB6.Agent31Raw132LD0LE3542Cover.cover
theorem cover_7232Bank := BB6.Agent31Raw132LDLF7232Cover.cover

/-- Independent Agent31 mod-5 derivation of the same 4517/4518 cylinders
    already covered by Agent20. These are cross-checks, not extra roster items. -/
theorem independent_4517Bank := BB6.Agent31Raw132LDLE.neverRD
theorem independent_4518Bank := BB6.Agent31Raw132LDLE.neverRF

/-- The exact existing RF-side Raw132 parent interface. Its hypotheses are
    still open child Covers; this alias is not a claim that RF is closed. -/
theorem rf_parent_Bank := BB6.Agent20Raw132.RF.root_cover

/-- Formally checked initial hub paths for the still-open 1RE/1759 residual.
    These finite paths support, but do not yet prove, the conjectured infinite growth. -/
theorem ld1759_blank_to_hub1Bank :=
  BB6.Agent47Raw132LD1759Hub.blank_to_hub1Hub
theorem ld1759_hub1_to_hub2Bank :=
  BB6.Agent47Raw132LD1759Hub.hub1_to_hub2Hub
theorem ld1759_hub2_to_hub3Bank :=
  BB6.Agent47Raw132LD1759Hub.hub2_to_hub3Hub
theorem ld1759_hub3_to_hub4Bank :=
  BB6.Agent47Raw132LD1759Hub.hub3_to_hub4Hub

/-- Reusable package of all 16 distinct LD sibling Covers at any weighted bound. -/
structure Covers (B : Nat) : Prop where
  c21 : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,21,17,0,14,18,24,13])
  c44 : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,9,13,23,17,0,14,18,24,4])
  c805 : Cover (WeightedBound B) BB6.Agent2Raw132RF805.table
  c2009 : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,2,13,15,17,24,14,23,4,3])
  c2529 : Cover (WeightedBound B) (BB6.Agent2Raw132LAPair.table false)
  c2605 : Cover (WeightedBound B) BB6.Agent2Raw132LA2605.table
  c2712 : Cover (WeightedBound B) (BB6.Agent2Raw132LAPair.table true)
  c3542 : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,3,13,24,17,20,14,16,2,0])
  c4516 : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,2,13,24,17,3,14,18,11,20])
  c4517 : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,13,13,24,17,3,14,18,11,20])
  c4518 : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,21,13,24,17,3,14,18,11,20])
  c4929 : Cover (WeightedBound B) (FAR.fromCodes [7,18,11,4,13,23,17,24,14,6,2,11])
  c7232 : Cover (WeightedBound B) (FAR.fromCodes [7,23,11,24,13,8,17,3,14,22,10,15])
  c11861 : Cover (WeightedBound B) (FAR.fromCodes [7,13,11,24,13,1,17,20,14,18,7,20])
  c10147 : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,1,17,20,14,18,5,0])
  c14341 : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,1,17,11,14,22,22,0])

theorem covers_Bank (B : Nat) : Covers B :=
  ⟨ cover_21Bank B, cover_44Bank B, cover_805Bank B, cover_2009Bank B,
    cover_2529Bank B, cover_2605Bank B, cover_2712Bank B, cover_3542Bank B,
    cover_4516Bank B, cover_4517Bank B, cover_4518Bank B, cover_4929Bank B,
    cover_7232Bank B, cover_11861Bank B, cover_10147Bank B, cover_14341Bank B ⟩

#print axioms residualLabels_nodup_Bank
#print axioms residualLabels_length_Bank
#print axioms cover_21Bank
#print axioms cover_44Bank
#print axioms cover_11861Bank
#print axioms cover_4516Bank
#print axioms cover_4517Bank
#print axioms cover_4518Bank
#print axioms cover_4929Bank
#print axioms cover_2009Bank
#print axioms cover_805Bank
#print axioms cover_2605Bank
#print axioms cover_2529Bank
#print axioms cover_2712Bank
#print axioms cover_10147Bank
#print axioms cover_14341Bank
#print axioms cover_3542Bank
#print axioms cover_7232Bank
#print axioms independent_4517Bank
#print axioms independent_4518Bank
#print axioms rf_parent_Bank
#print axioms ld1759_blank_to_hub1Bank
#print axioms ld1759_hub1_to_hub2Bank
#print axioms ld1759_hub2_to_hub3Bank
#print axioms ld1759_hub3_to_hub4Bank
#print axioms covers_Bank

end BB6.Agent47Raw132LDSiblingBank
