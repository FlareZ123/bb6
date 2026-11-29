import RosterWeightedDelayAudit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

/-- Coalescence with the globally maximal member, bypassing the local
    score valley at member 0. -/
def group205OneWitness : Witness :=
  ⟨"1RB0LF_1RC---_0RD1LC_1LE0RE_1LF1RA_1RA0LA",
   "1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE",
   [2,19,21,3,22,17,17,11,18,10,13,0],
   [4,5,0,1,2,3],[5,0,1,2,3,4],true,true,44,51⟩

def group205ThreeWitness : Witness :=
  ⟨"1RB1LC_1LC0RC_1LD0RB_1LE---_0LF1RE_1RA0LA",
   "1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE",
   [2,19,21,3,22,17,17,11,18,10,13,0],
   [2,3,4,5,0,1],[5,0,1,2,3,4],false,true,48,51⟩

theorem group205OneValid : Valid group205OneWitness := by decide
theorem group205ThreeValid : Valid group205ThreeWitness := by decide

theorem group205OneWeightedTransfer (B : Nat)
    (h : WeightedBound B m_g205_i2) : WeightedBound B m_g205_i1 := by
  apply valid_weighted_bound group205OneWitness group205OneValid B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g205_i1) 0 := hd
    rw [delaySet_g205_i1] at hd'
    simp at hd'
    omega
  · change 0 ∈ delays (zeroNext m_g205_i2) 0
    rw [delaySet_g205_i2]
    simp
  · decide
  · exact h

theorem group205ThreeWeightedTransfer (B : Nat)
    (h : WeightedBound B m_g205_i2) : WeightedBound B m_g205_i3 := by
  apply valid_weighted_bound group205ThreeWitness group205ThreeValid B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g205_i3) 0 := hd
    rw [delaySet_g205_i3] at hd'
    simp at hd'
    omega
  · change 0 ∈ delays (zeroNext m_g205_i2) 0
    rw [delaySet_g205_i2]
    simp
  · decide
  · exact h

#print axioms group205OneWeightedTransfer
#print axioms group205ThreeWeightedTransfer

end BB6.RosterMerge
