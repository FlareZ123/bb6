import RosterWeightedDelayAudit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

/-- Direct collision bypassing the member-15 score valley. -/
def group192Witness : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LE---",
   "1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD",
   [2,7,9,4,23,1,15,6,14,7,22,0],
   [4,1,2,0,3,5],[5,3,2,0,1,4],true,false,25,44⟩

theorem group192Valid : Valid group192Witness := by decide

theorem group192WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i3) : WeightedBound B m_g192_i24 := by
  apply valid_weighted_bound group192Witness group192Valid B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i24) 0 := hd
    rw [delaySet_g192_i24] at hd'
    simp at hd'
    omega
  · change 0 ∈ delays (zeroNext m_g192_i3) 0
    rw [delaySet_g192_i3]
    simp
  · decide
  · exact h

#print axioms group192WeightedTransfer

end BB6.RosterMerge
