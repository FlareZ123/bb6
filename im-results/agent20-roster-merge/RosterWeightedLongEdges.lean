import RosterLongG23I2From
import RosterLongG23I2To
import RosterLongG200I3From
import RosterLongG200I3To
import RosterLongG200I1From
import RosterLongG200I1To

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

theorem long_g23_i2_valid : Valid long_g23_i2_w :=
  validOfRootRuns long_g23_i2_w long_g23_i2_common
    (by unfold conjugates; decide) (by unfold conjugates; decide)
    long_g23_i2_from_run0_3864 long_g23_i2_to_run0_5744

theorem long_g23_i2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g23_i0) : WeightedBound B m_g23_i2 := by
  apply valid_weighted_bound long_g23_i2_w long_g23_i2_valid B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g23_i2) 0 := by
      simpa [m_g23_i2, long_g23_i2_w] using hd
    rw [delaySet_g23_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g23_i0) 0 := by
      rw [delaySet_g23_i0]
      simp
    simpa [m_g23_i0, long_g23_i2_w] using hmem
  · change 3864 + 0 ≤ 5744 + 0
    omega
  · simpa [m_g23_i0, long_g23_i2_w] using h
#print axioms long_g23_i2_WeightedTransfer

theorem long_g200_i3_valid : Valid long_g200_i3_w :=
  validOfRootRuns long_g200_i3_w long_g200_i3_common
    (by unfold conjugates; decide) (by unfold conjugates; decide)
    long_g200_i3_from_run0_2128 long_g200_i3_to_run0_3135

theorem long_g200_i3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g200_i0) : WeightedBound B m_g200_i3 := by
  apply valid_weighted_bound long_g200_i3_w long_g200_i3_valid B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g200_i3) 0 := by
      simpa [m_g200_i3, long_g200_i3_w] using hd
    rw [delaySet_g200_i3] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g200_i0) 0 := by
      rw [delaySet_g200_i0]
      simp
    simpa [m_g200_i0, long_g200_i3_w] using hmem
  · change 2128 + 0 ≤ 3135 + 1
    omega
  · simpa [m_g200_i0, long_g200_i3_w] using h
#print axioms long_g200_i3_WeightedTransfer

theorem long_g200_i1_valid : Valid long_g200_i1_w :=
  validOfRootRuns long_g200_i1_w long_g200_i1_common
    (by unfold conjugates; decide) (by unfold conjugates; decide)
    long_g200_i1_from_run0_2140 long_g200_i1_to_run0_3149

theorem long_g200_i1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g200_i2) : WeightedBound B m_g200_i1 := by
  apply valid_weighted_bound long_g200_i1_w long_g200_i1_valid B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g200_i1) 0 := by
      simpa [m_g200_i1, long_g200_i1_w] using hd
    rw [delaySet_g200_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g200_i2) 0 := by
      rw [delaySet_g200_i2]
      simp
    simpa [m_g200_i2, long_g200_i1_w] using hmem
  · change 2140 + 0 ≤ 3149 + 1
    omega
  · simpa [m_g200_i2, long_g200_i1_w] using h
#print axioms long_g200_i1_WeightedTransfer

#print axioms group356WeightedTransfer

end BB6.RosterMerge
