import RosterWeightedDelayAudit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

/-- Weighted root-merge transfer for group 7, edge 16 -> 1. -/
def edgeWitness_g7_f16_t1 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0RE---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---",
   [2,9,9,4,23,1,15,18,14,7,7,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g7_f16_t1 : Valid edgeWitness_g7_f16_t1 := by decide

theorem edge_g7_f16_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g7_i1) :
    WeightedBound B m_g7_i16 := by
  have hv : Valid edgeWitness_g7_f16_t1 := edgeValid_g7_f16_t1
  apply valid_weighted_bound edgeWitness_g7_f16_t1 hv B 3 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g7_i16) 0 := by
      simpa [m_g7_i16, edgeWitness_g7_f16_t1, Witness.reverse] using hd
    rw [delaySet_g7_i16] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g7_i1) 0 := by
      rw [delaySet_g7_i1]
      simp
    simpa [m_g7_i1, edgeWitness_g7_f16_t1, Witness.reverse] using hmem
  · change 0 + 3 ≤ 5 + 0
    omega
  · simpa [m_g7_i1, edgeWitness_g7_f16_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 7, edge 13 -> 9. -/
def edgeWitness_g7_f13_t9 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0RB---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LA---",
   [2,7,9,4,23,1,15,18,14,7,11,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g7_f13_t9 : Valid edgeWitness_g7_f13_t9 := by decide

theorem edge_g7_f13_t9_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g7_i9) :
    WeightedBound B m_g7_i13 := by
  have hv : Valid edgeWitness_g7_f13_t9 := edgeValid_g7_f13_t9
  apply valid_weighted_bound edgeWitness_g7_f13_t9 hv B 2 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g7_i13) 0 := by
      simpa [m_g7_i13, edgeWitness_g7_f13_t9, Witness.reverse] using hd
    rw [delaySet_g7_i13] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g7_i9) 0 := by
      rw [delaySet_g7_i9]
      simp
    simpa [m_g7_i9, edgeWitness_g7_f13_t9, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 1
    omega
  · simpa [m_g7_i9, edgeWitness_g7_f13_t9, Witness.reverse] using h

/-- Weighted root-merge transfer for group 7, edge 10 -> 3. -/
def edgeWitness_g7_f10_t3 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RC---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LB---",
   [2,7,9,4,23,1,15,6,14,7,8,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g7_f10_t3 : Valid edgeWitness_g7_f10_t3 := by decide

theorem edge_g7_f10_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g7_i3) :
    WeightedBound B m_g7_i10 := by
  have hv : Valid edgeWitness_g7_f10_t3 := edgeValid_g7_f10_t3
  apply valid_weighted_bound edgeWitness_g7_f10_t3 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g7_i10) 0 := by
      simpa [m_g7_i10, edgeWitness_g7_f10_t3, Witness.reverse] using hd
    rw [delaySet_g7_i10] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g7_i3) 0 := by
      rw [delaySet_g7_i3]
      simp
    simpa [m_g7_i3, edgeWitness_g7_f10_t3, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g7_i3, edgeWitness_g7_f10_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 7, edge 5 -> 4. -/
def edgeWitness_g7_f5_t4 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---",
   "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RC---",
   [2,9,9,4,23,1,15,6,14,7,8,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g7_f5_t4 : Valid edgeWitness_g7_f5_t4 := by decide

theorem edge_g7_f5_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g7_i5) :
    WeightedBound B m_g7_i4 := by
  have hv : Valid edgeWitness_g7_f5_t4.reverse := reverse_valid edgeWitness_g7_f5_t4 (edgeValid_g7_f5_t4)
  apply valid_weighted_bound edgeWitness_g7_f5_t4.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g7_i4) 0 := by
      simpa [m_g7_i4, edgeWitness_g7_f5_t4, Witness.reverse] using hd
    rw [delaySet_g7_i4] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g7_i5) 0 := by
      rw [delaySet_g7_i5]
      simp
    simpa [m_g7_i5, edgeWitness_g7_f5_t4, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g7_i5, edgeWitness_g7_f5_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 7, edge 14 -> 6. -/
def edgeWitness_g7_f14_t6 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LA---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0RB---",
   [2,9,9,4,23,1,15,18,14,7,11,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g7_f14_t6 : Valid edgeWitness_g7_f14_t6 := by decide

theorem edge_g7_f14_t6_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g7_i14) :
    WeightedBound B m_g7_i6 := by
  have hv : Valid edgeWitness_g7_f14_t6.reverse := reverse_valid edgeWitness_g7_f14_t6 (edgeValid_g7_f14_t6)
  apply valid_weighted_bound edgeWitness_g7_f14_t6.reverse hv B 2 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g7_i6) 0 := by
      simpa [m_g7_i6, edgeWitness_g7_f14_t6, Witness.reverse] using hd
    rw [delaySet_g7_i6] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g7_i14) 0 := by
      rw [delaySet_g7_i14]
      simp
    simpa [m_g7_i14, edgeWitness_g7_f14_t6, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 1
    omega
  · simpa [m_g7_i14, edgeWitness_g7_f14_t6, Witness.reverse] using h

/-- Weighted root-merge transfer for group 7, edge 18 -> 8. -/
def edgeWitness_g7_f18_t8 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0RE---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LD---",
   [2,7,9,4,23,1,15,18,14,7,7,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g7_f18_t8 : Valid edgeWitness_g7_f18_t8 := by decide

theorem edge_g7_f18_t8_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g7_i8) :
    WeightedBound B m_g7_i18 := by
  have hv : Valid edgeWitness_g7_f18_t8 := edgeValid_g7_f18_t8
  apply valid_weighted_bound edgeWitness_g7_f18_t8 hv B 3 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g7_i18) 0 := by
      simpa [m_g7_i18, edgeWitness_g7_f18_t8, Witness.reverse] using hd
    rw [delaySet_g7_i18] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g7_i8) 0 := by
      rw [delaySet_g7_i8]
      simp
    simpa [m_g7_i8, edgeWitness_g7_f18_t8, Witness.reverse] using hmem
  · change 0 + 3 ≤ 5 + 0
    omega
  · simpa [m_g7_i8, edgeWitness_g7_f18_t8, Witness.reverse] using h

/-- Weighted root-merge transfer for group 9, edge 1 -> 0. -/
def edgeWitness_g9_f1_t0 : Witness :=
  ⟨"1RB0RD_1LC0RA_1RD0LB_1RE0LD_1RA1RF_0RB---",
   "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---",
   [2,0,21,4,17,8,14,5,18,11,16,13],
   [3,1,2,4,5,0],[2,4,5,3,1,0],true,true,113,117⟩
theorem edgeValid_g9_f1_t0 : Valid edgeWitness_g9_f1_t0 := by decide

theorem edge_g9_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g9_i0) :
    WeightedBound B m_g9_i1 := by
  have hv : Valid edgeWitness_g9_f1_t0 := edgeValid_g9_f1_t0
  apply valid_weighted_bound edgeWitness_g9_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g9_i1) 0 := by
      simpa [m_g9_i1, edgeWitness_g9_f1_t0, Witness.reverse] using hd
    rw [delaySet_g9_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g9_i0) 0 := by
      rw [delaySet_g9_i0]
      simp
    simpa [m_g9_i0, edgeWitness_g9_f1_t0, Witness.reverse] using hmem
  · change 113 + 0 ≤ 117 + 0
    omega
  · simpa [m_g9_i0, edgeWitness_g9_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 12, edge 1 -> 0. -/
def edgeWitness_g12_f1_t0 : Witness :=
  ⟨"1RB0LC_0LA0RC_1RD0RF_1LE1RB_1RF0LE_0RA---",
   "1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD",
   [2,9,19,3,22,11,18,19,8,0,23,6],
   [1,0,2,3,5,4],[5,4,1,0,2,3],false,false,8,4⟩
theorem edgeValid_g12_f1_t0 : Valid edgeWitness_g12_f1_t0 := by decide

theorem edge_g12_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g12_i1) :
    WeightedBound B m_g12_i0 := by
  have hv : Valid edgeWitness_g12_f1_t0.reverse := reverse_valid edgeWitness_g12_f1_t0 (edgeValid_g12_f1_t0)
  apply valid_weighted_bound edgeWitness_g12_f1_t0.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g12_i0) 0 := by
      simpa [m_g12_i0, edgeWitness_g12_f1_t0, Witness.reverse] using hd
    rw [delaySet_g12_i0] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g12_i1) 0 := by
      rw [delaySet_g12_i1]
      simp
    simpa [m_g12_i1, edgeWitness_g12_f1_t0, Witness.reverse] using hmem
  · change 4 + 0 ≤ 8 + 1
    omega
  · simpa [m_g12_i1, edgeWitness_g12_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 12, edge 2 -> 1. -/
def edgeWitness_g12_f2_t1 : Witness :=
  ⟨"1RB0RD_1LC1RF_1RD0LC_0RE---_1RF0LA_0LE0RA",
   "1RB0LC_0LA0RC_1RD0RF_1LE1RB_1RF0LE_0RA---",
   [2,9,19,3,22,11,18,19,8,0,23,6],
   [2,3,5,4,1,0],[1,0,2,3,5,4],false,false,0,3⟩
theorem edgeValid_g12_f2_t1 : Valid edgeWitness_g12_f2_t1 := by decide

theorem edge_g12_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g12_i1) :
    WeightedBound B m_g12_i2 := by
  have hv : Valid edgeWitness_g12_f2_t1 := edgeValid_g12_f2_t1
  apply valid_weighted_bound edgeWitness_g12_f2_t1 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g12_i2) 0 := by
      simpa [m_g12_i2, edgeWitness_g12_f2_t1, Witness.reverse] using hd
    rw [delaySet_g12_i2] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g12_i1) 0 := by
      rw [delaySet_g12_i1]
      simp
    simpa [m_g12_i1, edgeWitness_g12_f2_t1, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 1
    omega
  · simpa [m_g12_i1, edgeWitness_g12_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 13, edge 3 -> 2. -/
def edgeWitness_g13_f3_t2 : Witness :=
  ⟨"1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB0RA_1LD---",
   "1RB0RE_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---",
   [2,3,10,11,13,6,24,7,22,0,13,20],
   [5,0,1,3,2,4],[2,0,1,3,5,4],true,true,1,1⟩
theorem edgeValid_g13_f3_t2 : Valid edgeWitness_g13_f3_t2 := by decide

theorem edge_g13_f3_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g13_i2) :
    WeightedBound B m_g13_i3 := by
  have hv : Valid edgeWitness_g13_f3_t2 := edgeValid_g13_f3_t2
  apply valid_weighted_bound edgeWitness_g13_f3_t2 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g13_i3) 0 := by
      simpa [m_g13_i3, edgeWitness_g13_f3_t2, Witness.reverse] using hd
    rw [delaySet_g13_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g13_i2) 0 := by
      rw [delaySet_g13_i2]
      simp
    simpa [m_g13_i2, edgeWitness_g13_f3_t2, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g13_i2, edgeWitness_g13_f3_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 20, edge 1 -> 0. -/
def edgeWitness_g20_f1_t0 : Witness :=
  ⟨"1RB0RB_1RC0LA_1LD1RA_1RB1LE_0LF1LD_---0LB",
   "1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB",
   [2,15,0,4,22,13,23,6,15,24,22,10],
   [5,3,4,2,0,1],[2,3,4,0,5,1],false,false,1,1⟩
theorem edgeValid_g20_f1_t0 : Valid edgeWitness_g20_f1_t0 := by decide

theorem edge_g20_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g20_i0) :
    WeightedBound B m_g20_i1 := by
  have hv : Valid edgeWitness_g20_f1_t0 := edgeValid_g20_f1_t0
  apply valid_weighted_bound edgeWitness_g20_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g20_i1) 0 := by
      simpa [m_g20_i1, edgeWitness_g20_f1_t0, Witness.reverse] using hd
    rw [delaySet_g20_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g20_i0) 0 := by
      rw [delaySet_g20_i0]
      simp
    simpa [m_g20_i0, edgeWitness_g20_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g20_i0, edgeWitness_g20_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 23, edge 1 -> 0. -/
def edgeWitness_g23_f1_t0 : Witness :=
  ⟨"1RB1LD_1LC0LC_1RE0RA_0LB---_1LF0RC_1LD1LE",
   "1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB",
   [2,0,15,3,22,11,18,9,20,13,13,16],
   [4,1,2,0,3,5],[5,0,1,2,3,4],false,true,4,1⟩
theorem edgeValid_g23_f1_t0 : Valid edgeWitness_g23_f1_t0 := by decide

theorem edge_g23_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g23_i1) :
    WeightedBound B m_g23_i0 := by
  have hv : Valid edgeWitness_g23_f1_t0.reverse := reverse_valid edgeWitness_g23_f1_t0 (edgeValid_g23_f1_t0)
  apply valid_weighted_bound edgeWitness_g23_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g23_i0) 0 := by
      simpa [m_g23_i0, edgeWitness_g23_f1_t0, Witness.reverse] using hd
    rw [delaySet_g23_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g23_i1) 0 := by
      rw [delaySet_g23_i1]
      simp
    simpa [m_g23_i1, edgeWitness_g23_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 4 + 0
    omega
  · simpa [m_g23_i1, edgeWitness_g23_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 28, edge 1 -> 0. -/
def edgeWitness_g28_f1_t0 : Witness :=
  ⟨"1RB---_1RC1LB_1RD1RF_1RE0RE_1LB1RD_1RA0LF",
   "1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA",
   [14,2,21,13,16,21,13,17,18,11,15,0],
   [5,2,3,0,1,4],[1,2,3,4,5,0],true,false,28,47⟩
theorem edgeValid_g28_f1_t0 : Valid edgeWitness_g28_f1_t0 := by decide

theorem edge_g28_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g28_i0) :
    WeightedBound B m_g28_i1 := by
  have hv : Valid edgeWitness_g28_f1_t0 := edgeValid_g28_f1_t0
  apply valid_weighted_bound edgeWitness_g28_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g28_i1) 0 := by
      simpa [m_g28_i1, edgeWitness_g28_f1_t0, Witness.reverse] using hd
    rw [delaySet_g28_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g28_i0) 0 := by
      rw [delaySet_g28_i0]
      simp
    simpa [m_g28_i0, edgeWitness_g28_f1_t0, Witness.reverse] using hmem
  · change 28 + 0 ≤ 47 + 0
    omega
  · simpa [m_g28_i0, edgeWitness_g28_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 3 -> 0. -/
def edgeWitness_g31_f3_t0 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RB---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---",
   [2,7,9,4,23,1,15,18,14,7,2,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g31_f3_t0 : Valid edgeWitness_g31_f3_t0 := by decide

theorem edge_g31_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i3) :
    WeightedBound B m_g31_i0 := by
  have hv : Valid edgeWitness_g31_f3_t0.reverse := reverse_valid edgeWitness_g31_f3_t0 (edgeValid_g31_f3_t0)
  apply valid_weighted_bound edgeWitness_g31_f3_t0.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i0) 0 := by
      simpa [m_g31_i0, edgeWitness_g31_f3_t0, Witness.reverse] using hd
    rw [delaySet_g31_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g31_i3) 0 := by
      rw [delaySet_g31_i3]
      simp
    simpa [m_g31_i3, edgeWitness_g31_f3_t0, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g31_i3, edgeWitness_g31_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 19 -> 1. -/
def edgeWitness_g31_f19_t1 : Witness :=
  ⟨"1RB1RC_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA",
   "1RB0LB_0LC0RE_0RE0LD_1LA1LB_1RF---_1LC0RB",
   [2,9,9,4,23,0,18,13,14,7,19,1],
   [3,5,0,2,4,1],[5,0,1,3,2,4],true,false,0,3⟩
theorem edgeValid_g31_f19_t1 : Valid edgeWitness_g31_f19_t1 := by decide

theorem edge_g31_f19_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i1) :
    WeightedBound B m_g31_i19 := by
  have hv : Valid edgeWitness_g31_f19_t1 := edgeValid_g31_f19_t1
  apply valid_weighted_bound edgeWitness_g31_f19_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i19) 0 := by
      simpa [m_g31_i19, edgeWitness_g31_f19_t1, Witness.reverse] using hd
    rw [delaySet_g31_i19] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g31_i1) 0 := by
      rw [delaySet_g31_i1]
      simp
    simpa [m_g31_i1, edgeWitness_g31_f19_t1, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g31_i1, edgeWitness_g31_f19_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 6 -> 2. -/
def edgeWitness_g31_f6_t2 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_1LA---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LE_0LC0RF_1RB---",
   [2,9,10,5,24,0,24,1,16,13,14,7],
   [5,1,3,0,4,2],[3,5,1,4,0,2],true,false,5,0⟩
theorem edgeValid_g31_f6_t2 : Valid edgeWitness_g31_f6_t2 := by decide

theorem edge_g31_f6_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i6) :
    WeightedBound B m_g31_i2 := by
  have hv : Valid edgeWitness_g31_f6_t2.reverse := reverse_valid edgeWitness_g31_f6_t2 (edgeValid_g31_f6_t2)
  apply valid_weighted_bound edgeWitness_g31_f6_t2.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i2) 0 := by
      simpa [m_g31_i2, edgeWitness_g31_f6_t2, Witness.reverse] using hd
    rw [delaySet_g31_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g31_i6) 0 := by
      rw [delaySet_g31_i6]
      simp
    simpa [m_g31_i6, edgeWitness_g31_f6_t2, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g31_i6, edgeWitness_g31_f6_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 24 -> 2. -/
def edgeWitness_g31_f24_t2 : Witness :=
  ⟨"1RB---_1LC0RF_0RE0LD_1LE1LF_1RB0LF_0LC0RA",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LE_0LC0RF_1RB---",
   [2,9,10,5,24,0,24,1,16,13,14,7],
   [2,5,1,4,3,0],[3,5,1,4,0,2],false,false,1,1⟩
theorem edgeValid_g31_f24_t2 : Valid edgeWitness_g31_f24_t2 := by decide

theorem edge_g31_f24_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i2) :
    WeightedBound B m_g31_i24 := by
  have hv : Valid edgeWitness_g31_f24_t2 := edgeValid_g31_f24_t2
  apply valid_weighted_bound edgeWitness_g31_f24_t2 hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i24) 0 := by
      simpa [m_g31_i24, edgeWitness_g31_f24_t2, Witness.reverse] using hd
    rw [delaySet_g31_i24] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g31_i2) 0 := by
      rw [delaySet_g31_i2]
      simp
    simpa [m_g31_i2, edgeWitness_g31_f24_t2, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [m_g31_i2, edgeWitness_g31_f24_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 18 -> 5. -/
def edgeWitness_g31_f18_t5 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RF_0LC---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---",
   [2,9,10,5,2,0,24,1,16,15,14,7],
   [3,5,1,4,0,2],[5,1,3,0,4,2],false,true,0,5⟩
theorem edgeValid_g31_f18_t5 : Valid edgeWitness_g31_f18_t5 := by decide

theorem edge_g31_f18_t5_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i5) :
    WeightedBound B m_g31_i18 := by
  have hv : Valid edgeWitness_g31_f18_t5 := edgeValid_g31_f18_t5
  apply valid_weighted_bound edgeWitness_g31_f18_t5 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i18) 0 := by
      simpa [m_g31_i18, edgeWitness_g31_f18_t5, Witness.reverse] using hd
    rw [delaySet_g31_i18] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g31_i5) 0 := by
      rw [delaySet_g31_i5]
      simp
    simpa [m_g31_i5, edgeWitness_g31_f18_t5, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g31_i5, edgeWitness_g31_f18_t5, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 23 -> 10. -/
def edgeWitness_g31_f23_t10 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_0RB---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LE_0LC0RF_0LC---",
   [2,9,10,5,2,0,24,1,16,13,14,7],
   [5,1,3,0,4,2],[3,5,1,4,0,2],true,false,5,0⟩
theorem edgeValid_g31_f23_t10 : Valid edgeWitness_g31_f23_t10 := by decide

theorem edge_g31_f23_t10_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i23) :
    WeightedBound B m_g31_i10 := by
  have hv : Valid edgeWitness_g31_f23_t10.reverse := reverse_valid edgeWitness_g31_f23_t10 (edgeValid_g31_f23_t10)
  apply valid_weighted_bound edgeWitness_g31_f23_t10.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i10) 0 := by
      simpa [m_g31_i10, edgeWitness_g31_f23_t10, Witness.reverse] using hd
    rw [delaySet_g31_i10] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g31_i23) 0 := by
      rw [delaySet_g31_i23]
      simp
    simpa [m_g31_i23, edgeWitness_g31_f23_t10, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g31_i23, edgeWitness_g31_f23_t10, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 15 -> 11. -/
def edgeWitness_g31_f15_t11 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RD_0RA---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LE_0LC1RF_0LB---",
   [2,9,16,11,20,23,19,5,7,18,10,0],
   [3,0,1,4,2,5],[1,3,0,2,4,5],false,true,5,0⟩
theorem edgeValid_g31_f15_t11 : Valid edgeWitness_g31_f15_t11 := by decide

theorem edge_g31_f15_t11_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i15) :
    WeightedBound B m_g31_i11 := by
  have hv : Valid edgeWitness_g31_f15_t11.reverse := reverse_valid edgeWitness_g31_f15_t11 (edgeValid_g31_f15_t11)
  apply valid_weighted_bound edgeWitness_g31_f15_t11.reverse hv B 2 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i11) 0 := by
      simpa [m_g31_i11, edgeWitness_g31_f15_t11, Witness.reverse] using hd
    rw [delaySet_g31_i11] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g31_i15) 0 := by
      rw [delaySet_g31_i15]
      simp
    simpa [m_g31_i15, edgeWitness_g31_f15_t11, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 1
    omega
  · simpa [m_g31_i15, edgeWitness_g31_f15_t11, Witness.reverse] using h

/-- Weighted root-merge transfer for group 31, edge 21 -> 20. -/
def edgeWitness_g31_f21_t20 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RB---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LC---",
   [2,9,9,4,23,1,15,18,14,7,2,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g31_f21_t20 : Valid edgeWitness_g31_f21_t20 := by decide

theorem edge_g31_f21_t20_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g31_i21) :
    WeightedBound B m_g31_i20 := by
  have hv : Valid edgeWitness_g31_f21_t20.reverse := reverse_valid edgeWitness_g31_f21_t20 (edgeValid_g31_f21_t20)
  apply valid_weighted_bound edgeWitness_g31_f21_t20.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g31_i20) 0 := by
      simpa [m_g31_i20, edgeWitness_g31_f21_t20, Witness.reverse] using hd
    rw [delaySet_g31_i20] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g31_i21) 0 := by
      rw [delaySet_g31_i21]
      simp
    simpa [m_g31_i21, edgeWitness_g31_f21_t20, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g31_i21, edgeWitness_g31_f21_t20, Witness.reverse] using h

/-- Weighted root-merge transfer for group 32, edge 1 -> 0. -/
def edgeWitness_g32_f1_t0 : Witness :=
  ⟨"1RB1LD_1RC0LE_1LA1RB_0LA0LB_0RE1RF_0RA---",
   "1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---",
   [1,14,3,0,16,23,18,7,9,10,21,16],
   [2,3,5,4,0,1],[3,5,2,4,0,1],true,true,65,28⟩
theorem edgeValid_g32_f1_t0 : Valid edgeWitness_g32_f1_t0 := by decide

theorem edge_g32_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g32_i1) :
    WeightedBound B m_g32_i0 := by
  have hv : Valid edgeWitness_g32_f1_t0.reverse := reverse_valid edgeWitness_g32_f1_t0 (edgeValid_g32_f1_t0)
  apply valid_weighted_bound edgeWitness_g32_f1_t0.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g32_i0) 0 := by
      simpa [m_g32_i0, edgeWitness_g32_f1_t0, Witness.reverse] using hd
    rw [delaySet_g32_i0] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g32_i1) 0 := by
      rw [delaySet_g32_i1]
      simp
    simpa [m_g32_i1, edgeWitness_g32_f1_t0, Witness.reverse] using hmem
  · change 28 + 0 ≤ 65 + 1
    omega
  · simpa [m_g32_i1, edgeWitness_g32_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 35, edge 1 -> 0. -/
def edgeWitness_g35_f1_t0 : Witness :=
  ⟨"1RB---_1LC0RA_1RD0LC_0RE1RB_0LB1RF_0RB0LB",
   "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---",
   [2,8,21,4,17,9,14,0,6,14,8,13],
   [3,1,2,4,5,0],[2,4,5,1,0,3],true,true,1,3⟩
theorem edgeValid_g35_f1_t0 : Valid edgeWitness_g35_f1_t0 := by decide

theorem edge_g35_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g35_i0) :
    WeightedBound B m_g35_i1 := by
  have hv : Valid edgeWitness_g35_f1_t0 := edgeValid_g35_f1_t0
  apply valid_weighted_bound edgeWitness_g35_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g35_i1) 0 := by
      simpa [m_g35_i1, edgeWitness_g35_f1_t0, Witness.reverse] using hd
    rw [delaySet_g35_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g35_i0) 0 := by
      rw [delaySet_g35_i0]
      simp
    simpa [m_g35_i0, edgeWitness_g35_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 3 + 0
    omega
  · simpa [m_g35_i0, edgeWitness_g35_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 37, edge 3 -> 0. -/
def edgeWitness_g37_f3_t0 : Witness :=
  ⟨"1RB0RF_1LC0RA_1RA0LD_0LE1LC_0RC0LC_1RB---",
   "1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA",
   [2,8,15,10,17,6,7,20,20,3,17,0],
   [2,4,1,3,0,5],[5,4,1,3,0,2],true,true,1,1⟩
theorem edgeValid_g37_f3_t0 : Valid edgeWitness_g37_f3_t0 := by decide

theorem edge_g37_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g37_i0) :
    WeightedBound B m_g37_i3 := by
  have hv : Valid edgeWitness_g37_f3_t0 := edgeValid_g37_f3_t0
  apply valid_weighted_bound edgeWitness_g37_f3_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g37_i3) 0 := by
      simpa [m_g37_i3, edgeWitness_g37_f3_t0, Witness.reverse] using hd
    rw [delaySet_g37_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g37_i0) 0 := by
      rw [delaySet_g37_i0]
      simp
    simpa [m_g37_i0, edgeWitness_g37_f3_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g37_i0, edgeWitness_g37_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 38, edge 1 -> 0. -/
def edgeWitness_g38_f1_t0 : Witness :=
  ⟨"1RB0LD_0RC---_1LD0RF_0LE0RC_1RC1LF_0LA1LB",
   "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---",
   [2,9,21,16,13,10,5,18,24,1,9,0],
   [4,5,2,0,1,3],[1,2,0,3,4,5],false,false,0,5⟩
theorem edgeValid_g38_f1_t0 : Valid edgeWitness_g38_f1_t0 := by decide

theorem edge_g38_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g38_i0) :
    WeightedBound B m_g38_i1 := by
  have hv : Valid edgeWitness_g38_f1_t0 := edgeValid_g38_f1_t0
  apply valid_weighted_bound edgeWitness_g38_f1_t0 hv B 1 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g38_i1) 0 := by
      simpa [m_g38_i1, edgeWitness_g38_f1_t0, Witness.reverse] using hd
    rw [delaySet_g38_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g38_i0) 0 := by
      rw [delaySet_g38_i0]
      simp
    simpa [m_g38_i0, edgeWitness_g38_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 5 + 1
    omega
  · simpa [m_g38_i0, edgeWitness_g38_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 38, edge 2 -> 0. -/
def edgeWitness_g38_f2_t0 : Witness :=
  ⟨"1RB0LD_0RC0LA_1LA1RD_0RF1RE_0LA---_1LE0RB",
   "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---",
   [2,9,21,16,13,10,5,18,24,1,9,0],
   [2,0,1,3,5,4],[1,2,0,3,4,5],true,false,8,3⟩
theorem edgeValid_g38_f2_t0 : Valid edgeWitness_g38_f2_t0 := by decide

theorem edge_g38_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g38_i2) :
    WeightedBound B m_g38_i0 := by
  have hv : Valid edgeWitness_g38_f2_t0.reverse := reverse_valid edgeWitness_g38_f2_t0 (edgeValid_g38_f2_t0)
  apply valid_weighted_bound edgeWitness_g38_f2_t0.reverse hv B 1 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g38_i0) 0 := by
      simpa [m_g38_i0, edgeWitness_g38_f2_t0, Witness.reverse] using hd
    rw [delaySet_g38_i0] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g38_i2) 0 := by
      rw [delaySet_g38_i2]
      simp
    simpa [m_g38_i2, edgeWitness_g38_f2_t0, Witness.reverse] using hmem
  · change 3 + 1 ≤ 8 + 1
    omega
  · simpa [m_g38_i2, edgeWitness_g38_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 39, edge 1 -> 0. -/
def edgeWitness_g39_f1_t0 : Witness :=
  ⟨"1RB1LE_0LC0RE_1LE1LD_1LB0LB_1RF0RC_---0RA",
   "1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE",
   [2,9,15,16,23,8,13,1,0,12,19,15],
   [5,0,1,3,2,4],[1,2,4,5,0,3],false,true,2,9⟩
theorem edgeValid_g39_f1_t0 : Valid edgeWitness_g39_f1_t0 := by decide

theorem edge_g39_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g39_i0) :
    WeightedBound B m_g39_i1 := by
  have hv : Valid edgeWitness_g39_f1_t0 := edgeValid_g39_f1_t0
  apply valid_weighted_bound edgeWitness_g39_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g39_i1) 0 := by
      simpa [m_g39_i1, edgeWitness_g39_f1_t0, Witness.reverse] using hd
    rw [delaySet_g39_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g39_i0) 0 := by
      rw [delaySet_g39_i0]
      simp
    simpa [m_g39_i0, edgeWitness_g39_f1_t0, Witness.reverse] using hmem
  · change 2 + 0 ≤ 9 + 1
    omega
  · simpa [m_g39_i0, edgeWitness_g39_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 40, edge 1 -> 0. -/
def edgeWitness_g40_f1_t0 : Witness :=
  ⟨"1RB0LC_1RC0RE_1LD0RF_1LA1LD_0RA1RA_1RE---",
   "1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---",
   [2,14,15,10,16,1,23,6,20,23,13,0],
   [1,2,3,4,0,5],[3,4,1,2,0,5],true,false,68,35⟩
theorem edgeValid_g40_f1_t0 : Valid edgeWitness_g40_f1_t0 := by decide

theorem edge_g40_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g40_i1) :
    WeightedBound B m_g40_i0 := by
  have hv : Valid edgeWitness_g40_f1_t0.reverse := reverse_valid edgeWitness_g40_f1_t0 (edgeValid_g40_f1_t0)
  apply valid_weighted_bound edgeWitness_g40_f1_t0.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g40_i0) 0 := by
      simpa [m_g40_i0, edgeWitness_g40_f1_t0, Witness.reverse] using hd
    rw [delaySet_g40_i0] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g40_i1) 0 := by
      rw [delaySet_g40_i1]
      simp
    simpa [m_g40_i1, edgeWitness_g40_f1_t0, Witness.reverse] using hmem
  · change 35 + 0 ≤ 68 + 1
    omega
  · simpa [m_g40_i1, edgeWitness_g40_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 46, edge 1 -> 0. -/
def edgeWitness_g46_f1_t0 : Witness :=
  ⟨"1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD0RA",
   "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---",
   [2,1,21,4,10,11,24,7,19,0,13,8],
   [4,0,1,3,5,2],[3,5,0,1,2,4],false,false,3,0⟩
theorem edgeValid_g46_f1_t0 : Valid edgeWitness_g46_f1_t0 := by decide

theorem edge_g46_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g46_i1) :
    WeightedBound B m_g46_i0 := by
  have hv : Valid edgeWitness_g46_f1_t0.reverse := reverse_valid edgeWitness_g46_f1_t0 (edgeValid_g46_f1_t0)
  apply valid_weighted_bound edgeWitness_g46_f1_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g46_i0) 0 := by
      simpa [m_g46_i0, edgeWitness_g46_f1_t0, Witness.reverse] using hd
    rw [delaySet_g46_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g46_i1) 0 := by
      rw [delaySet_g46_i1]
      simp
    simpa [m_g46_i1, edgeWitness_g46_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 3 + 0
    omega
  · simpa [m_g46_i1, edgeWitness_g46_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 55, edge 1 -> 0. -/
def edgeWitness_g55_f1_t0 : Witness :=
  ⟨"1RB1LE_1RC0RB_1RD1RF_1LA0LD_1RB0LD_---0RA",
   "1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE",
   [14,1,15,16,23,9,0,5,13,24,13,9],
   [4,0,1,2,5,3],[5,0,1,2,4,3],true,true,1,1⟩
theorem edgeValid_g55_f1_t0 : Valid edgeWitness_g55_f1_t0 := by decide

theorem edge_g55_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g55_i0) :
    WeightedBound B m_g55_i1 := by
  have hv : Valid edgeWitness_g55_f1_t0 := edgeValid_g55_f1_t0
  apply valid_weighted_bound edgeWitness_g55_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g55_i1) 0 := by
      simpa [m_g55_i1, edgeWitness_g55_f1_t0, Witness.reverse] using hd
    rw [delaySet_g55_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g55_i0) 0 := by
      rw [delaySet_g55_i0]
      simp
    simpa [m_g55_i0, edgeWitness_g55_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g55_i0, edgeWitness_g55_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 59, edge 1 -> 0. -/
def edgeWitness_g59_f1_t0 : Witness :=
  ⟨"1RB1RD_1RC0RF_0LD0RE_1RF0LC_1LC---_1RA0LB",
   "1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD",
   [2,9,22,1,13,0,23,6,24,20,19,10],
   [4,5,0,1,2,3],[2,0,1,3,4,5],false,true,5,0⟩
theorem edgeValid_g59_f1_t0 : Valid edgeWitness_g59_f1_t0 := by decide

theorem edge_g59_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g59_i1) :
    WeightedBound B m_g59_i0 := by
  have hv : Valid edgeWitness_g59_f1_t0.reverse := reverse_valid edgeWitness_g59_f1_t0 (edgeValid_g59_f1_t0)
  apply valid_weighted_bound edgeWitness_g59_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g59_i0) 0 := by
      simpa [m_g59_i0, edgeWitness_g59_f1_t0, Witness.reverse] using hd
    rw [delaySet_g59_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g59_i1) 0 := by
      rw [delaySet_g59_i1]
      simp
    simpa [m_g59_i1, edgeWitness_g59_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 5 + 0
    omega
  · simpa [m_g59_i1, edgeWitness_g59_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 61, edge 2 -> 0. -/
def edgeWitness_g61_f2_t0 : Witness :=
  ⟨"1RB1LA_1LC0RE_1LF1LD_1RB0LC_1LB1RA_---0LA",
   "1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE",
   [14,9,16,17,13,24,0,6,19,2,19,18],
   [5,0,1,4,2,3],[4,0,1,2,5,3],false,false,1,1⟩
theorem edgeValid_g61_f2_t0 : Valid edgeWitness_g61_f2_t0 := by decide

theorem edge_g61_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g61_i0) :
    WeightedBound B m_g61_i2 := by
  have hv : Valid edgeWitness_g61_f2_t0 := edgeValid_g61_f2_t0
  apply valid_weighted_bound edgeWitness_g61_f2_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g61_i2) 0 := by
      simpa [m_g61_i2, edgeWitness_g61_f2_t0, Witness.reverse] using hd
    rw [delaySet_g61_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g61_i0) 0 := by
      rw [delaySet_g61_i0]
      simp
    simpa [m_g61_i0, edgeWitness_g61_f2_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g61_i0, edgeWitness_g61_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 62, edge 1 -> 0. -/
def edgeWitness_g62_f1_t0 : Witness :=
  ⟨"1RB1LD_1RC1RB_1LA1LE_0LC0LA_1LF0RE_1LC---",
   "1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---",
   [2,3,15,16,23,13,18,10,20,23,14,0],
   [2,4,1,0,3,5],[1,2,4,0,3,5],false,true,39,59⟩
theorem edgeValid_g62_f1_t0 : Valid edgeWitness_g62_f1_t0 := by decide

theorem edge_g62_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g62_i0) :
    WeightedBound B m_g62_i1 := by
  have hv : Valid edgeWitness_g62_f1_t0 := edgeValid_g62_f1_t0
  apply valid_weighted_bound edgeWitness_g62_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g62_i1) 0 := by
      simpa [m_g62_i1, edgeWitness_g62_f1_t0, Witness.reverse] using hd
    rw [delaySet_g62_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g62_i0) 0 := by
      rw [delaySet_g62_i0]
      simp
    simpa [m_g62_i0, edgeWitness_g62_f1_t0, Witness.reverse] using hmem
  · change 39 + 0 ≤ 59 + 1
    omega
  · simpa [m_g62_i0, edgeWitness_g62_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 66, edge 1 -> 0. -/
def edgeWitness_g66_f1_t0 : Witness :=
  ⟨"1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RC---",
   "1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA",
   [2,1,21,4,10,23,24,7,19,0,13,8],
   [3,5,0,1,2,4],[4,0,1,3,5,2],false,false,0,3⟩
theorem edgeValid_g66_f1_t0 : Valid edgeWitness_g66_f1_t0 := by decide

theorem edge_g66_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g66_i0) :
    WeightedBound B m_g66_i1 := by
  have hv : Valid edgeWitness_g66_f1_t0 := edgeValid_g66_f1_t0
  apply valid_weighted_bound edgeWitness_g66_f1_t0 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g66_i1) 0 := by
      simpa [m_g66_i1, edgeWitness_g66_f1_t0, Witness.reverse] using hd
    rw [delaySet_g66_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g66_i0) 0 := by
      rw [delaySet_g66_i0]
      simp
    simpa [m_g66_i0, edgeWitness_g66_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 3 + 0
    omega
  · simpa [m_g66_i0, edgeWitness_g66_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 68, edge 1 -> 0. -/
def edgeWitness_g68_f1_t0 : Witness :=
  ⟨"1RB0LA_1RC1RE_1LD0RE_0LF1RE_1RB0RC_---1LA",
   "1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF",
   [2,21,0,16,23,12,23,4,24,21,13,9],
   [3,4,5,0,2,1],[2,4,5,0,1,3],false,false,1,1⟩
theorem edgeValid_g68_f1_t0 : Valid edgeWitness_g68_f1_t0 := by decide

theorem edge_g68_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g68_i0) :
    WeightedBound B m_g68_i1 := by
  have hv : Valid edgeWitness_g68_f1_t0 := edgeValid_g68_f1_t0
  apply valid_weighted_bound edgeWitness_g68_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g68_i1) 0 := by
      simpa [m_g68_i1, edgeWitness_g68_f1_t0, Witness.reverse] using hd
    rw [delaySet_g68_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g68_i0) 0 := by
      rw [delaySet_g68_i0]
      simp
    simpa [m_g68_i0, edgeWitness_g68_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g68_i0, edgeWitness_g68_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 31 -> 27. -/
def edgeWitness_g70_f31_t27 : Witness :=
  ⟨"1RB1RD_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA",
   "1RB0LB_0LC0RE_0RE0LD_1LA1LE_1RF---_1LC0RB",
   [2,9,9,4,23,0,18,15,14,7,19,1],
   [3,5,0,2,4,1],[5,0,1,3,2,4],true,false,0,3⟩
theorem edgeValid_g70_f31_t27 : Valid edgeWitness_g70_f31_t27 := by decide

theorem edge_g70_f31_t27_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i27) :
    WeightedBound B m_g70_i31 := by
  have hv : Valid edgeWitness_g70_f31_t27 := edgeValid_g70_f31_t27
  apply valid_weighted_bound edgeWitness_g70_f31_t27 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i31) 0 := by
      simpa [m_g70_i31, edgeWitness_g70_f31_t27, Witness.reverse] using hd
    rw [delaySet_g70_i31] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i27) 0 := by
      rw [delaySet_g70_i27]
      simp
    simpa [m_g70_i27, edgeWitness_g70_f31_t27, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g70_i27, edgeWitness_g70_f31_t27, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 10 -> 1. -/
def edgeWitness_g70_f10_t1 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RF0LD_1LA1LF_0LC0RF_1RB---",
   "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RA",
   [2,9,9,4,23,0,18,15,14,7,23,1],
   [5,4,1,3,0,2],[2,4,1,3,5,0],false,false,1,1⟩
theorem edgeValid_g70_f10_t1 : Valid edgeWitness_g70_f10_t1 := by decide

theorem edge_g70_f10_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i1) :
    WeightedBound B m_g70_i10 := by
  have hv : Valid edgeWitness_g70_f10_t1 := edgeValid_g70_f10_t1
  apply valid_weighted_bound edgeWitness_g70_f10_t1 hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i10) 0 := by
      simpa [m_g70_i10, edgeWitness_g70_f10_t1, Witness.reverse] using hd
    rw [delaySet_g70_i10] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g70_i1) 0 := by
      rw [delaySet_g70_i1]
      simp
    simpa [m_g70_i1, edgeWitness_g70_f10_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [m_g70_i1, edgeWitness_g70_f10_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 34 -> 2. -/
def edgeWitness_g70_f34_t2 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_1RC---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---",
   [2,9,9,4,23,1,15,6,14,7,20,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g70_f34_t2 : Valid edgeWitness_g70_f34_t2 := by decide

theorem edge_g70_f34_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i2) :
    WeightedBound B m_g70_i34 := by
  have hv : Valid edgeWitness_g70_f34_t2 := edgeValid_g70_f34_t2
  apply valid_weighted_bound edgeWitness_g70_f34_t2 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i34) 0 := by
      simpa [m_g70_i34, edgeWitness_g70_f34_t2, Witness.reverse] using hd
    rw [delaySet_g70_i34] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i2) 0 := by
      rw [delaySet_g70_i2]
      simp
    simpa [m_g70_i2, edgeWitness_g70_f34_t2, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i2, edgeWitness_g70_f34_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 42 -> 5. -/
def edgeWitness_g70_f42_t5 : Witness :=
  ⟨"1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---",
   "1RB---_0RC0LE_1RD0LF_1LB0RF_1LC0LA_0LB0RC",
   [2,9,9,4,23,1,15,6,14,7,20,0],
   [3,2,4,0,1,5],[5,1,2,4,3,0],true,false,4,1⟩
theorem edgeValid_g70_f42_t5 : Valid edgeWitness_g70_f42_t5 := by decide

theorem edge_g70_f42_t5_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i42) :
    WeightedBound B m_g70_i5 := by
  have hv : Valid edgeWitness_g70_f42_t5.reverse := reverse_valid edgeWitness_g70_f42_t5 (edgeValid_g70_f42_t5)
  apply valid_weighted_bound edgeWitness_g70_f42_t5.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i5) 0 := by
      simpa [m_g70_i5, edgeWitness_g70_f42_t5, Witness.reverse] using hd
    rw [delaySet_g70_i5] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i42) 0 := by
      rw [delaySet_g70_i42]
      simp
    simpa [m_g70_i42, edgeWitness_g70_f42_t5, Witness.reverse] using hmem
  · change 1 + 0 ≤ 4 + 0
    omega
  · simpa [m_g70_i42, edgeWitness_g70_f42_t5, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 28 -> 3. -/
def edgeWitness_g70_f28_t3 : Witness :=
  ⟨"1RB---_1LC0RF_0RE0LD_1LE1LA_1RB0LF_0LC0RA",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RF_1RB---",
   [2,9,10,5,24,0,24,1,16,15,14,7],
   [2,5,1,4,3,0],[3,5,1,4,0,2],false,false,1,1⟩
theorem edgeValid_g70_f28_t3 : Valid edgeWitness_g70_f28_t3 := by decide

theorem edge_g70_f28_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i3) :
    WeightedBound B m_g70_i28 := by
  have hv : Valid edgeWitness_g70_f28_t3 := edgeValid_g70_f28_t3
  apply valid_weighted_bound edgeWitness_g70_f28_t3 hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i28) 0 := by
      simpa [m_g70_i28, edgeWitness_g70_f28_t3, Witness.reverse] using hd
    rw [delaySet_g70_i28] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g70_i3) 0 := by
      rw [delaySet_g70_i3]
      simp
    simpa [m_g70_i3, edgeWitness_g70_f28_t3, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [m_g70_i3, edgeWitness_g70_f28_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 30 -> 3. -/
def edgeWitness_g70_f30_t3 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_1LA---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RF_1RB---",
   [2,9,10,5,24,0,24,1,16,15,14,7],
   [5,1,3,0,4,2],[3,5,1,4,0,2],true,false,5,0⟩
theorem edgeValid_g70_f30_t3 : Valid edgeWitness_g70_f30_t3 := by decide

theorem edge_g70_f30_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i30) :
    WeightedBound B m_g70_i3 := by
  have hv : Valid edgeWitness_g70_f30_t3.reverse := reverse_valid edgeWitness_g70_f30_t3 (edgeValid_g70_f30_t3)
  apply valid_weighted_bound edgeWitness_g70_f30_t3.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i3) 0 := by
      simpa [m_g70_i3, edgeWitness_g70_f30_t3, Witness.reverse] using hd
    rw [delaySet_g70_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i30) 0 := by
      rw [delaySet_g70_i30]
      simp
    simpa [m_g70_i30, edgeWitness_g70_f30_t3, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i30, edgeWitness_g70_f30_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 26 -> 6. -/
def edgeWitness_g70_f26_t6 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LA---",
   "1RB---_1LC0RF_0RE0LD_1LE1LA_1RB0LF_0LC0RE",
   [2,9,9,4,23,1,15,18,14,7,23,0],
   [4,1,2,0,3,5],[5,4,1,3,2,0],true,false,6,1⟩
theorem edgeValid_g70_f26_t6 : Valid edgeWitness_g70_f26_t6 := by decide

theorem edge_g70_f26_t6_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i26) :
    WeightedBound B m_g70_i6 := by
  have hv : Valid edgeWitness_g70_f26_t6.reverse := reverse_valid edgeWitness_g70_f26_t6 (edgeValid_g70_f26_t6)
  apply valid_weighted_bound edgeWitness_g70_f26_t6.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i6) 0 := by
      simpa [m_g70_i6, edgeWitness_g70_f26_t6, Witness.reverse] using hd
    rw [delaySet_g70_i6] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i26) 0 := by
      rw [delaySet_g70_i26]
      simp
    simpa [m_g70_i26, edgeWitness_g70_f26_t6, Witness.reverse] using hmem
  · change 1 + 0 ≤ 6 + 0
    omega
  · simpa [m_g70_i26, edgeWitness_g70_f26_t6, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 50 -> 26. -/
def edgeWitness_g70_f50_t26 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1RB---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LA---",
   [2,9,9,4,23,1,15,18,14,7,23,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g70_f50_t26 : Valid edgeWitness_g70_f50_t26 := by decide

theorem edge_g70_f50_t26_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i26) :
    WeightedBound B m_g70_i50 := by
  have hv : Valid edgeWitness_g70_f50_t26 := edgeValid_g70_f50_t26
  apply valid_weighted_bound edgeWitness_g70_f50_t26 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i50) 0 := by
      simpa [m_g70_i50, edgeWitness_g70_f50_t26, Witness.reverse] using hd
    rw [delaySet_g70_i50] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i26) 0 := by
      rw [delaySet_g70_i26]
      simp
    simpa [m_g70_i26, edgeWitness_g70_f50_t26, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i26, edgeWitness_g70_f50_t26, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 8 -> 7. -/
def edgeWitness_g70_f8_t7 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1RE---",
   [2,7,9,4,23,1,15,18,14,7,19,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g70_f8_t7 : Valid edgeWitness_g70_f8_t7 := by decide

theorem edge_g70_f8_t7_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i8) :
    WeightedBound B m_g70_i7 := by
  have hv : Valid edgeWitness_g70_f8_t7.reverse := reverse_valid edgeWitness_g70_f8_t7 (edgeValid_g70_f8_t7)
  apply valid_weighted_bound edgeWitness_g70_f8_t7.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i7) 0 := by
      simpa [m_g70_i7, edgeWitness_g70_f8_t7, Witness.reverse] using hd
    rw [delaySet_g70_i7] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i8) 0 := by
      rw [delaySet_g70_i8]
      simp
    simpa [m_g70_i8, edgeWitness_g70_f8_t7, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i8, edgeWitness_g70_f8_t7, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 47 -> 13. -/
def edgeWitness_g70_f47_t13 : Witness :=
  ⟨"1RB---_0LC0RB_0RE0LD_1LE1LA_1RF0LB_1LC0RB",
   "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LD---",
   [2,7,9,4,23,1,15,18,14,7,19,0],
   [5,0,1,3,2,4],[3,2,4,0,1,5],false,true,3,0⟩
theorem edgeValid_g70_f47_t13 : Valid edgeWitness_g70_f47_t13 := by decide

theorem edge_g70_f47_t13_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i47) :
    WeightedBound B m_g70_i13 := by
  have hv : Valid edgeWitness_g70_f47_t13.reverse := reverse_valid edgeWitness_g70_f47_t13 (edgeValid_g70_f47_t13)
  apply valid_weighted_bound edgeWitness_g70_f47_t13.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i13) 0 := by
      simpa [m_g70_i13, edgeWitness_g70_f47_t13, Witness.reverse] using hd
    rw [delaySet_g70_i13] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i47) 0 := by
      rw [delaySet_g70_i47]
      simp
    simpa [m_g70_i47, edgeWitness_g70_f47_t13, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g70_i47, edgeWitness_g70_f47_t13, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 49 -> 48. -/
def edgeWitness_g70_f49_t48 : Witness :=
  ⟨"1RB1RE_1LC0RC_0RD0LC_0LE0RA_1LF---_1RD0LC",
   "1RB0LB_0LC0RB_0RE0LD_1LA1LE_1RF---_1LC0RB",
   [2,7,9,4,23,0,18,15,14,7,19,1],
   [3,5,0,1,2,4],[5,0,1,3,2,4],true,false,0,3⟩
theorem edgeValid_g70_f49_t48 : Valid edgeWitness_g70_f49_t48 := by decide

theorem edge_g70_f49_t48_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i48) :
    WeightedBound B m_g70_i49 := by
  have hv : Valid edgeWitness_g70_f49_t48 := edgeValid_g70_f49_t48
  apply valid_weighted_bound edgeWitness_g70_f49_t48 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i49) 0 := by
      simpa [m_g70_i49, edgeWitness_g70_f49_t48, Witness.reverse] using hd
    rw [delaySet_g70_i49] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i48) 0 := by
      rw [delaySet_g70_i48]
      simp
    simpa [m_g70_i48, edgeWitness_g70_f49_t48, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g70_i48, edgeWitness_g70_f49_t48, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 20 -> 12. -/
def edgeWitness_g70_f20_t12 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LE---",
   "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RD---",
   [2,7,9,4,23,1,15,6,14,7,10,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g70_f20_t12 : Valid edgeWitness_g70_f20_t12 := by decide

theorem edge_g70_f20_t12_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i20) :
    WeightedBound B m_g70_i12 := by
  have hv : Valid edgeWitness_g70_f20_t12.reverse := reverse_valid edgeWitness_g70_f20_t12 (edgeValid_g70_f20_t12)
  apply valid_weighted_bound edgeWitness_g70_f20_t12.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i12) 0 := by
      simpa [m_g70_i12, edgeWitness_g70_f20_t12, Witness.reverse] using hd
    rw [delaySet_g70_i12] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i20) 0 := by
      rw [delaySet_g70_i20]
      simp
    simpa [m_g70_i20, edgeWitness_g70_f20_t12, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i20, edgeWitness_g70_f20_t12, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 22 -> 18. -/
def edgeWitness_g70_f22_t18 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RD---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---",
   [2,9,9,4,23,1,15,6,14,7,10,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g70_f22_t18 : Valid edgeWitness_g70_f22_t18 := by decide

theorem edge_g70_f22_t18_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i18) :
    WeightedBound B m_g70_i22 := by
  have hv : Valid edgeWitness_g70_f22_t18 := edgeValid_g70_f22_t18
  apply valid_weighted_bound edgeWitness_g70_f22_t18 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i22) 0 := by
      simpa [m_g70_i22, edgeWitness_g70_f22_t18, Witness.reverse] using hd
    rw [delaySet_g70_i22] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i18) 0 := by
      rw [delaySet_g70_i18]
      simp
    simpa [m_g70_i18, edgeWitness_g70_f22_t18, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i18, edgeWitness_g70_f22_t18, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 43 -> 25. -/
def edgeWitness_g70_f43_t25 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LB---",
   "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_1RC---",
   [2,7,9,4,23,1,15,6,14,7,20,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g70_f43_t25 : Valid edgeWitness_g70_f43_t25 := by decide

theorem edge_g70_f43_t25_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i43) :
    WeightedBound B m_g70_i25 := by
  have hv : Valid edgeWitness_g70_f43_t25.reverse := reverse_valid edgeWitness_g70_f43_t25 (edgeValid_g70_f43_t25)
  apply valid_weighted_bound edgeWitness_g70_f43_t25.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i25) 0 := by
      simpa [m_g70_i25, edgeWitness_g70_f43_t25, Witness.reverse] using hd
    rw [delaySet_g70_i25] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i43) 0 := by
      rw [delaySet_g70_i43]
      simp
    simpa [m_g70_i43, edgeWitness_g70_f43_t25, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i43, edgeWitness_g70_f43_t25, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 46 -> 29. -/
def edgeWitness_g70_f46_t29 : Witness :=
  ⟨"1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LE---",
   "1RB---_0RC0LE_1RD0LF_1LB0RF_1LC0LA_0LB0RF",
   [2,7,9,4,23,1,15,6,14,7,20,0],
   [3,2,4,0,1,5],[5,1,2,4,3,0],true,false,4,1⟩
theorem edgeValid_g70_f46_t29 : Valid edgeWitness_g70_f46_t29 := by decide

theorem edge_g70_f46_t29_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i46) :
    WeightedBound B m_g70_i29 := by
  have hv : Valid edgeWitness_g70_f46_t29.reverse := reverse_valid edgeWitness_g70_f46_t29 (edgeValid_g70_f46_t29)
  apply valid_weighted_bound edgeWitness_g70_f46_t29.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i29) 0 := by
      simpa [m_g70_i29, edgeWitness_g70_f46_t29, Witness.reverse] using hd
    rw [delaySet_g70_i29] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i46) 0 := by
      rw [delaySet_g70_i46]
      simp
    simpa [m_g70_i46, edgeWitness_g70_f46_t29, Witness.reverse] using hmem
  · change 1 + 0 ≤ 4 + 0
    omega
  · simpa [m_g70_i46, edgeWitness_g70_f46_t29, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 44 -> 32. -/
def edgeWitness_g70_f44_t32 : Witness :=
  ⟨"1RB---_0LC0RE_0RE0LD_1LE1LA_1RF0LB_1LC0RB",
   "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LD---",
   [2,9,9,4,23,1,15,18,14,7,19,0],
   [5,0,1,3,2,4],[3,2,4,0,1,5],false,true,3,0⟩
theorem edgeValid_g70_f44_t32 : Valid edgeWitness_g70_f44_t32 := by decide

theorem edge_g70_f44_t32_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i44) :
    WeightedBound B m_g70_i32 := by
  have hv : Valid edgeWitness_g70_f44_t32.reverse := reverse_valid edgeWitness_g70_f44_t32 (edgeValid_g70_f44_t32)
  apply valid_weighted_bound edgeWitness_g70_f44_t32.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i32) 0 := by
      simpa [m_g70_i32, edgeWitness_g70_f44_t32, Witness.reverse] using hd
    rw [delaySet_g70_i32] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i44) 0 := by
      rw [delaySet_g70_i44]
      simp
    simpa [m_g70_i44, edgeWitness_g70_f44_t32, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g70_i44, edgeWitness_g70_f44_t32, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 51 -> 38. -/
def edgeWitness_g70_f51_t38 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1RE---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LD---",
   [2,9,9,4,23,1,15,18,14,7,19,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g70_f51_t38 : Valid edgeWitness_g70_f51_t38 := by decide

theorem edge_g70_f51_t38_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i38) :
    WeightedBound B m_g70_i51 := by
  have hv : Valid edgeWitness_g70_f51_t38 := edgeValid_g70_f51_t38
  apply valid_weighted_bound edgeWitness_g70_f51_t38 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i51) 0 := by
      simpa [m_g70_i51, edgeWitness_g70_f51_t38, Witness.reverse] using hd
    rw [delaySet_g70_i51] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i38) 0 := by
      rw [delaySet_g70_i38]
      simp
    simpa [m_g70_i38, edgeWitness_g70_f51_t38, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i38, edgeWitness_g70_f51_t38, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 36 -> 35. -/
def edgeWitness_g70_f36_t35 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LA---",
   "1RB---_1LC0RF_0RE0LD_1LE1LA_1RB0LF_0LC0RF",
   [2,7,9,4,23,1,15,18,14,7,23,0],
   [4,1,2,0,3,5],[5,4,1,3,2,0],true,false,6,1⟩
theorem edgeValid_g70_f36_t35 : Valid edgeWitness_g70_f36_t35 := by decide

theorem edge_g70_f36_t35_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i36) :
    WeightedBound B m_g70_i35 := by
  have hv : Valid edgeWitness_g70_f36_t35.reverse := reverse_valid edgeWitness_g70_f36_t35 (edgeValid_g70_f36_t35)
  apply valid_weighted_bound edgeWitness_g70_f36_t35.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i35) 0 := by
      simpa [m_g70_i35, edgeWitness_g70_f36_t35, Witness.reverse] using hd
    rw [delaySet_g70_i35] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i36) 0 := by
      rw [delaySet_g70_i36]
      simp
    simpa [m_g70_i36, edgeWitness_g70_f36_t35, Witness.reverse] using hmem
  · change 1 + 0 ≤ 6 + 0
    omega
  · simpa [m_g70_i36, edgeWitness_g70_f36_t35, Witness.reverse] using h

/-- Weighted root-merge transfer for group 70, edge 39 -> 36. -/
def edgeWitness_g70_f39_t36 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1RB---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LA---",
   [2,7,9,4,23,1,15,18,14,7,23,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g70_f39_t36 : Valid edgeWitness_g70_f39_t36 := by decide

theorem edge_g70_f39_t36_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g70_i36) :
    WeightedBound B m_g70_i39 := by
  have hv : Valid edgeWitness_g70_f39_t36 := edgeValid_g70_f39_t36
  apply valid_weighted_bound edgeWitness_g70_f39_t36 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g70_i39) 0 := by
      simpa [m_g70_i39, edgeWitness_g70_f39_t36, Witness.reverse] using hd
    rw [delaySet_g70_i39] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g70_i36) 0 := by
      rw [delaySet_g70_i36]
      simp
    simpa [m_g70_i36, edgeWitness_g70_f39_t36, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g70_i36, edgeWitness_g70_f39_t36, Witness.reverse] using h

/-- Weighted root-merge transfer for group 73, edge 1 -> 0. -/
def edgeWitness_g73_f1_t0 : Witness :=
  ⟨"1RB0RD_0LC0RF_1RD0LB_1RE0LA_1RA1RC_1LB---",
   "1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---",
   [2,9,22,1,13,0,23,6,24,20,19,10],
   [5,0,1,3,4,2],[1,3,4,5,0,2],false,false,4,0⟩
theorem edgeValid_g73_f1_t0 : Valid edgeWitness_g73_f1_t0 := by decide

theorem edge_g73_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g73_i1) :
    WeightedBound B m_g73_i0 := by
  have hv : Valid edgeWitness_g73_f1_t0.reverse := reverse_valid edgeWitness_g73_f1_t0 (edgeValid_g73_f1_t0)
  apply valid_weighted_bound edgeWitness_g73_f1_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g73_i0) 0 := by
      simpa [m_g73_i0, edgeWitness_g73_f1_t0, Witness.reverse] using hd
    rw [delaySet_g73_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g73_i1) 0 := by
      rw [delaySet_g73_i1]
      simp
    simpa [m_g73_i1, edgeWitness_g73_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 4 + 0
    omega
  · simpa [m_g73_i1, edgeWitness_g73_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 76, edge 1 -> 0. -/
def edgeWitness_g76_f1_t0 : Witness :=
  ⟨"1RB0RD_1RC1LA_0LD0RE_1RF0LC_1LC---_1RA1RF",
   "1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE",
   [2,9,22,1,13,0,23,22,24,8,19,17],
   [4,5,0,1,2,3],[2,0,1,3,4,5],false,true,5,0⟩
theorem edgeValid_g76_f1_t0 : Valid edgeWitness_g76_f1_t0 := by decide

theorem edge_g76_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g76_i1) :
    WeightedBound B m_g76_i0 := by
  have hv : Valid edgeWitness_g76_f1_t0.reverse := reverse_valid edgeWitness_g76_f1_t0 (edgeValid_g76_f1_t0)
  apply valid_weighted_bound edgeWitness_g76_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g76_i0) 0 := by
      simpa [m_g76_i0, edgeWitness_g76_f1_t0, Witness.reverse] using hd
    rw [delaySet_g76_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g76_i1) 0 := by
      rw [delaySet_g76_i1]
      simp
    simpa [m_g76_i1, edgeWitness_g76_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 5 + 0
    omega
  · simpa [m_g76_i1, edgeWitness_g76_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 89, edge 2 -> 1. -/
def edgeWitness_g89_f2_t1 : Witness :=
  ⟨"1RB---_1LC0LF_1RF0LD_1LE0RB_0LB1LA_0RD0RF",
   "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RE---",
   [2,1,21,4,10,23,24,7,16,0,13,8],
   [4,3,5,1,2,0],[5,0,1,2,3,4],true,true,3,6⟩
theorem edgeValid_g89_f2_t1 : Valid edgeWitness_g89_f2_t1 := by decide

theorem edge_g89_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g89_i1) :
    WeightedBound B m_g89_i2 := by
  have hv : Valid edgeWitness_g89_f2_t1 := edgeValid_g89_f2_t1
  apply valid_weighted_bound edgeWitness_g89_f2_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g89_i2) 0 := by
      simpa [m_g89_i2, edgeWitness_g89_f2_t1, Witness.reverse] using hd
    rw [delaySet_g89_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g89_i1) 0 := by
      rw [delaySet_g89_i1]
      simp
    simpa [m_g89_i1, edgeWitness_g89_f2_t1, Witness.reverse] using hmem
  · change 3 + 0 ≤ 6 + 0
    omega
  · simpa [m_g89_i1, edgeWitness_g89_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 93, edge 1 -> 0. -/
def edgeWitness_g93_f1_t0 : Witness :=
  ⟨"1RB1LD_1RC1RB_1LA0LF_1LC1LE_1LA0LA_---0RB",
   "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA",
   [14,2,21,16,23,21,17,13,14,6,0,9],
   [1,2,4,3,0,5],[2,4,1,3,0,5],false,false,6,5⟩
theorem edgeValid_g93_f1_t0 : Valid edgeWitness_g93_f1_t0 := by decide

theorem edge_g93_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g93_i1) :
    WeightedBound B m_g93_i0 := by
  have hv : Valid edgeWitness_g93_f1_t0.reverse := reverse_valid edgeWitness_g93_f1_t0 (edgeValid_g93_f1_t0)
  apply valid_weighted_bound edgeWitness_g93_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g93_i0) 0 := by
      simpa [m_g93_i0, edgeWitness_g93_f1_t0, Witness.reverse] using hd
    rw [delaySet_g93_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g93_i1) 0 := by
      rw [delaySet_g93_i1]
      simp
    simpa [m_g93_i1, edgeWitness_g93_f1_t0, Witness.reverse] using hmem
  · change 5 + 0 ≤ 6 + 0
    omega
  · simpa [m_g93_i1, edgeWitness_g93_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 94, edge 1 -> 0. -/
def edgeWitness_g94_f1_t0 : Witness :=
  ⟨"1RB0RD_0RC0LD_1LD1RA_0LE0RF_1RB0LB_0RB---",
   "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---",
   [2,9,21,16,11,6,13,3,13,7,1,0],
   [3,0,1,2,4,5],[4,0,1,2,3,5],true,true,1,1⟩
theorem edgeValid_g94_f1_t0 : Valid edgeWitness_g94_f1_t0 := by decide

theorem edge_g94_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g94_i0) :
    WeightedBound B m_g94_i1 := by
  have hv : Valid edgeWitness_g94_f1_t0 := edgeValid_g94_f1_t0
  apply valid_weighted_bound edgeWitness_g94_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g94_i1) 0 := by
      simpa [m_g94_i1, edgeWitness_g94_f1_t0, Witness.reverse] using hd
    rw [delaySet_g94_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g94_i0) 0 := by
      rw [delaySet_g94_i0]
      simp
    simpa [m_g94_i0, edgeWitness_g94_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [m_g94_i0, edgeWitness_g94_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 97, edge 1 -> 0. -/
def edgeWitness_g97_f1_t0 : Witness :=
  ⟨"1RB---_1LC0RA_0RE0LD_0LB1LE_0LB1RF_1RC0RF",
   "1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---",
   [2,9,10,17,10,20,19,6,13,5,16,0],
   [5,3,0,2,1,4],[4,0,1,3,2,5],true,true,1,3⟩
theorem edgeValid_g97_f1_t0 : Valid edgeWitness_g97_f1_t0 := by decide

theorem edge_g97_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g97_i0) :
    WeightedBound B m_g97_i1 := by
  have hv : Valid edgeWitness_g97_f1_t0 := edgeValid_g97_f1_t0
  apply valid_weighted_bound edgeWitness_g97_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g97_i1) 0 := by
      simpa [m_g97_i1, edgeWitness_g97_f1_t0, Witness.reverse] using hd
    rw [delaySet_g97_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g97_i0) 0 := by
      rw [delaySet_g97_i0]
      simp
    simpa [m_g97_i0, edgeWitness_g97_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 3 + 0
    omega
  · simpa [m_g97_i0, edgeWitness_g97_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 98, edge 1 -> 0. -/
def edgeWitness_g98_f1_t0 : Witness :=
  ⟨"1RB1RF_1RC0LD_1LB0RA_0RC0LE_1LD0LC_1RD---",
   "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC",
   [2,9,22,5,19,8,14,7,16,18,13,0],
   [4,3,1,0,2,5],[5,0,1,3,4,2],true,true,9,3⟩
theorem edgeValid_g98_f1_t0 : Valid edgeWitness_g98_f1_t0 := by decide

theorem edge_g98_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g98_i1) :
    WeightedBound B m_g98_i0 := by
  have hv : Valid edgeWitness_g98_f1_t0.reverse := reverse_valid edgeWitness_g98_f1_t0 (edgeValid_g98_f1_t0)
  apply valid_weighted_bound edgeWitness_g98_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g98_i0) 0 := by
      simpa [m_g98_i0, edgeWitness_g98_f1_t0, Witness.reverse] using hd
    rw [delaySet_g98_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g98_i1) 0 := by
      rw [delaySet_g98_i1]
      simp
    simpa [m_g98_i1, edgeWitness_g98_f1_t0, Witness.reverse] using hmem
  · change 3 + 0 ≤ 9 + 0
    omega
  · simpa [m_g98_i1, edgeWitness_g98_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 98, edge 2 -> 1. -/
def edgeWitness_g98_f2_t1 : Witness :=
  ⟨"1RB0RC_0LC0RA_1RE0LD_1LE1LF_1LC0RB_1LB---",
   "1RB1RF_1RC0LD_1LB0RA_0RC0LE_1LD0LC_1RD---",
   [2,9,22,5,19,8,14,7,16,18,13,0],
   [2,0,1,4,3,5],[4,3,1,0,2,5],false,true,3,0⟩
theorem edgeValid_g98_f2_t1 : Valid edgeWitness_g98_f2_t1 := by decide

theorem edge_g98_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g98_i2) :
    WeightedBound B m_g98_i1 := by
  have hv : Valid edgeWitness_g98_f2_t1.reverse := reverse_valid edgeWitness_g98_f2_t1 (edgeValid_g98_f2_t1)
  apply valid_weighted_bound edgeWitness_g98_f2_t1.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g98_i1) 0 := by
      simpa [m_g98_i1, edgeWitness_g98_f2_t1, Witness.reverse] using hd
    rw [delaySet_g98_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g98_i2) 0 := by
      rw [delaySet_g98_i2]
      simp
    simpa [m_g98_i2, edgeWitness_g98_f2_t1, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g98_i2, edgeWitness_g98_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 101, edge 1 -> 0. -/
def edgeWitness_g101_f1_t0 : Witness :=
  ⟨"1RB0LE_1LC0RA_1LD0LC_0RE0LA_0RD1LF_1RB---",
   "1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE",
   [2,9,1,22,17,8,17,0,24,3,19,12],
   [2,4,5,0,1,3],[3,4,5,0,1,2],true,true,1,1⟩
theorem edgeValid_g101_f1_t0 : Valid edgeWitness_g101_f1_t0 := by decide

theorem edge_g101_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g101_i0) :
    WeightedBound B m_g101_i1 := by
  have hv : Valid edgeWitness_g101_f1_t0 := edgeValid_g101_f1_t0
  apply valid_weighted_bound edgeWitness_g101_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g101_i1) 0 := by
      simpa [m_g101_i1, edgeWitness_g101_f1_t0, Witness.reverse] using hd
    rw [delaySet_g101_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g101_i0) 0 := by
      rw [delaySet_g101_i0]
      simp
    simpa [m_g101_i0, edgeWitness_g101_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g101_i0, edgeWitness_g101_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 106, edge 1 -> 0. -/
def edgeWitness_g106_f1_t0 : Witness :=
  ⟨"1RB1RE_0RC1LA_1LD0RD_1LB0RA_1RF0LE_1RA---",
   "1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---",
   [2,21,22,4,13,17,19,3,18,11,15,0],
   [2,0,1,3,4,5],[1,3,0,2,4,5],true,false,0,5⟩
theorem edgeValid_g106_f1_t0 : Valid edgeWitness_g106_f1_t0 := by decide

theorem edge_g106_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g106_i0) :
    WeightedBound B m_g106_i1 := by
  have hv : Valid edgeWitness_g106_f1_t0 := edgeValid_g106_f1_t0
  apply valid_weighted_bound edgeWitness_g106_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g106_i1) 0 := by
      simpa [m_g106_i1, edgeWitness_g106_f1_t0, Witness.reverse] using hd
    rw [delaySet_g106_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g106_i0) 0 := by
      rw [delaySet_g106_i0]
      simp
    simpa [m_g106_i0, edgeWitness_g106_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 5 + 1
    omega
  · simpa [m_g106_i0, edgeWitness_g106_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 106, edge 2 -> 0. -/
def edgeWitness_g106_f2_t0 : Witness :=
  ⟨"1RB---_1RC1RF_0RD1LB_1LE0RE_1LC0RB_1RA0LF",
   "1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---",
   [2,21,22,4,13,17,19,3,18,11,15,0],
   [5,2,0,1,3,4],[1,3,0,2,4,5],true,false,5,11⟩
theorem edgeValid_g106_f2_t0 : Valid edgeWitness_g106_f2_t0 := by decide

theorem edge_g106_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g106_i0) :
    WeightedBound B m_g106_i2 := by
  have hv : Valid edgeWitness_g106_f2_t0 := edgeValid_g106_f2_t0
  apply valid_weighted_bound edgeWitness_g106_f2_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g106_i2) 0 := by
      simpa [m_g106_i2, edgeWitness_g106_f2_t0, Witness.reverse] using hd
    rw [delaySet_g106_i2] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g106_i0) 0 := by
      rw [delaySet_g106_i0]
      simp
    simpa [m_g106_i0, edgeWitness_g106_f2_t0, Witness.reverse] using hmem
  · change 5 + 0 ≤ 11 + 1
    omega
  · simpa [m_g106_i0, edgeWitness_g106_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 107, edge 1 -> 0. -/
def edgeWitness_g107_f1_t0 : Witness :=
  ⟨"1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_1RB1RA",
   "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",
   [2,7,21,16,19,0,17,18,13,6,17,3],
   [5,4,0,1,2,3],[3,4,0,1,2,5],true,true,1,1⟩
theorem edgeValid_g107_f1_t0 : Valid edgeWitness_g107_f1_t0 := by decide

theorem edge_g107_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g107_i0) :
    WeightedBound B m_g107_i1 := by
  have hv : Valid edgeWitness_g107_f1_t0 := edgeValid_g107_f1_t0
  apply valid_weighted_bound edgeWitness_g107_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g107_i1) 0 := by
      simpa [m_g107_i1, edgeWitness_g107_f1_t0, Witness.reverse] using hd
    rw [delaySet_g107_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g107_i0) 0 := by
      rw [delaySet_g107_i0]
      simp
    simpa [m_g107_i0, edgeWitness_g107_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g107_i0, edgeWitness_g107_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 108, edge 1 -> 0. -/
def edgeWitness_g108_f1_t0 : Witness :=
  ⟨"1RB1RD_1LC0RA_---1LA_1LE0LB_1RB1LF_0LE0LD",
   "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE",
   [2,3,22,13,14,4,17,12,0,18,22,21],
   [5,3,4,2,1,0],[1,3,4,5,2,0],false,false,1,1⟩
theorem edgeValid_g108_f1_t0 : Valid edgeWitness_g108_f1_t0 := by decide

theorem edge_g108_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g108_i0) :
    WeightedBound B m_g108_i1 := by
  have hv : Valid edgeWitness_g108_f1_t0 := edgeValid_g108_f1_t0
  apply valid_weighted_bound edgeWitness_g108_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g108_i1) 0 := by
      simpa [m_g108_i1, edgeWitness_g108_f1_t0, Witness.reverse] using hd
    rw [delaySet_g108_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g108_i0) 0 := by
      rw [delaySet_g108_i0]
      simp
    simpa [m_g108_i0, edgeWitness_g108_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [m_g108_i0, edgeWitness_g108_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 109, edge 2 -> 0. -/
def edgeWitness_g109_f2_t0 : Witness :=
  ⟨"1RB1LA_1RC1RF_1RD---_1RE0RE_1LA1RD_1RA0LF",
   "1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA",
   [14,2,21,13,16,21,17,18,13,0,15,12],
   [2,3,4,0,1,5],[1,2,3,5,4,0],true,false,28,47⟩
theorem edgeValid_g109_f2_t0 : Valid edgeWitness_g109_f2_t0 := by decide

theorem edge_g109_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g109_i0) :
    WeightedBound B m_g109_i2 := by
  have hv : Valid edgeWitness_g109_f2_t0 := edgeValid_g109_f2_t0
  apply valid_weighted_bound edgeWitness_g109_f2_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g109_i2) 0 := by
      simpa [m_g109_i2, edgeWitness_g109_f2_t0, Witness.reverse] using hd
    rw [delaySet_g109_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g109_i0) 0 := by
      rw [delaySet_g109_i0]
      simp
    simpa [m_g109_i0, edgeWitness_g109_f2_t0, Witness.reverse] using hmem
  · change 28 + 0 ≤ 47 + 0
    omega
  · simpa [m_g109_i0, edgeWitness_g109_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 109, edge 3 -> 1. -/
def edgeWitness_g109_f3_t1 : Witness :=
  ⟨"1RB1LA_0RC1RF_1LD---_1RE0RE_1LA1RD_1RA0LF",
   "1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA",
   [2,15,22,0,17,9,18,6,13,23,23,16],
   [4,0,1,3,5,2],[5,4,0,2,1,3],true,false,32,51⟩
theorem edgeValid_g109_f3_t1 : Valid edgeWitness_g109_f3_t1 := by decide

theorem edge_g109_f3_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g109_i1) :
    WeightedBound B m_g109_i3 := by
  have hv : Valid edgeWitness_g109_f3_t1 := edgeValid_g109_f3_t1
  apply valid_weighted_bound edgeWitness_g109_f3_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g109_i3) 0 := by
      simpa [m_g109_i3, edgeWitness_g109_f3_t1, Witness.reverse] using hd
    rw [delaySet_g109_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g109_i1) 0 := by
      rw [delaySet_g109_i1]
      simp
    simpa [m_g109_i1, edgeWitness_g109_f3_t1, Witness.reverse] using hmem
  · change 32 + 0 ≤ 51 + 0
    omega
  · simpa [m_g109_i1, edgeWitness_g109_f3_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 117, edge 1 -> 0. -/
def edgeWitness_g117_f1_t0 : Witness :=
  ⟨"1RB0LF_0RC0RF_1RD0RC_1LE0RB_0RA0LD_0LE---",
   "1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF",
   [2,3,16,2,11,0,23,1,6,10,13,9],
   [5,0,1,3,4,2],[3,4,5,2,0,1],true,false,0,5⟩
theorem edgeValid_g117_f1_t0 : Valid edgeWitness_g117_f1_t0 := by decide

theorem edge_g117_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g117_i0) :
    WeightedBound B m_g117_i1 := by
  have hv : Valid edgeWitness_g117_f1_t0 := edgeValid_g117_f1_t0
  apply valid_weighted_bound edgeWitness_g117_f1_t0 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g117_i1) 0 := by
      simpa [m_g117_i1, edgeWitness_g117_f1_t0, Witness.reverse] using hd
    rw [delaySet_g117_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g117_i0) 0 := by
      rw [delaySet_g117_i0]
      simp
    simpa [m_g117_i0, edgeWitness_g117_f1_t0, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g117_i0, edgeWitness_g117_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 120, edge 1 -> 0. -/
def edgeWitness_g120_f1_t0 : Witness :=
  ⟨"1RB1LF_1RC0RD_1LD0LE_1RB0LC_1LA0RB_0LD---",
   "1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---",
   [2,0,21,4,22,8,14,5,18,9,21,13],
   [5,2,3,1,4,0],[1,2,3,4,5,0],false,false,1,1⟩
theorem edgeValid_g120_f1_t0 : Valid edgeWitness_g120_f1_t0 := by decide

theorem edge_g120_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g120_i0) :
    WeightedBound B m_g120_i1 := by
  have hv : Valid edgeWitness_g120_f1_t0 := edgeValid_g120_f1_t0
  apply valid_weighted_bound edgeWitness_g120_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g120_i1) 0 := by
      simpa [m_g120_i1, edgeWitness_g120_f1_t0, Witness.reverse] using hd
    rw [delaySet_g120_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g120_i0) 0 := by
      rw [delaySet_g120_i0]
      simp
    simpa [m_g120_i0, edgeWitness_g120_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [m_g120_i0, edgeWitness_g120_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 121, edge 1 -> 0. -/
def edgeWitness_g121_f1_t0 : Witness :=
  ⟨"1RB---_1RC0LE_1RD1RF_1LB0LE_1LC1LD_0RB1RA",
   "1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---",
   [2,15,16,11,14,0,18,13,22,24,20,11],
   [2,1,3,5,4,0],[1,3,5,4,0,2],true,true,5,13⟩
theorem edgeValid_g121_f1_t0 : Valid edgeWitness_g121_f1_t0 := by decide

theorem edge_g121_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g121_i0) :
    WeightedBound B m_g121_i1 := by
  have hv : Valid edgeWitness_g121_f1_t0 := edgeValid_g121_f1_t0
  apply valid_weighted_bound edgeWitness_g121_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g121_i1) 0 := by
      simpa [m_g121_i1, edgeWitness_g121_f1_t0, Witness.reverse] using hd
    rw [delaySet_g121_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g121_i0) 0 := by
      rw [delaySet_g121_i0]
      simp
    simpa [m_g121_i0, edgeWitness_g121_f1_t0, Witness.reverse] using hmem
  · change 5 + 0 ≤ 13 + 1
    omega
  · simpa [m_g121_i0, edgeWitness_g121_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 125, edge 1 -> 0. -/
def edgeWitness_g125_f1_t0 : Witness :=
  ⟨"1RB---_1LC0LB_0LD0RC_1RE1LA_1RF1LB_1LE1LC",
   "1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---",
   [2,7,21,16,23,18,24,0,15,13,13,6],
   [3,5,0,1,2,4],[1,2,4,5,0,3],false,false,5,0⟩
theorem edgeValid_g125_f1_t0 : Valid edgeWitness_g125_f1_t0 := by decide

theorem edge_g125_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g125_i1) :
    WeightedBound B m_g125_i0 := by
  have hv : Valid edgeWitness_g125_f1_t0.reverse := reverse_valid edgeWitness_g125_f1_t0 (edgeValid_g125_f1_t0)
  apply valid_weighted_bound edgeWitness_g125_f1_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g125_i0) 0 := by
      simpa [m_g125_i0, edgeWitness_g125_f1_t0, Witness.reverse] using hd
    rw [delaySet_g125_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g125_i1) 0 := by
      rw [delaySet_g125_i1]
      simp
    simpa [m_g125_i1, edgeWitness_g125_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 5 + 0
    omega
  · simpa [m_g125_i1, edgeWitness_g125_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 125, edge 4 -> 1. -/
def edgeWitness_g125_f4_t1 : Witness :=
  ⟨"1RB1RC_1LA1RE_0RD0LC_1LB1RF_1RC0RE_1LE---",
   "1RB---_1LC0LB_0LD0RC_1RE1LA_1RF1LB_1LE1LC",
   [2,7,21,16,23,18,24,0,15,13,13,6],
   [4,2,0,1,5,3],[3,5,0,1,2,4],true,false,3,2⟩
theorem edgeValid_g125_f4_t1 : Valid edgeWitness_g125_f4_t1 := by decide

theorem edge_g125_f4_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g125_i4) :
    WeightedBound B m_g125_i1 := by
  have hv : Valid edgeWitness_g125_f4_t1.reverse := reverse_valid edgeWitness_g125_f4_t1 (edgeValid_g125_f4_t1)
  apply valid_weighted_bound edgeWitness_g125_f4_t1.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g125_i1) 0 := by
      simpa [m_g125_i1, edgeWitness_g125_f4_t1, Witness.reverse] using hd
    rw [delaySet_g125_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g125_i4) 0 := by
      rw [delaySet_g125_i4]
      simp
    simpa [m_g125_i4, edgeWitness_g125_f4_t1, Witness.reverse] using hmem
  · change 2 + 0 ≤ 3 + 0
    omega
  · simpa [m_g125_i4, edgeWitness_g125_f4_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 125, edge 3 -> 2. -/
def edgeWitness_g125_f3_t2 : Witness :=
  ⟨"1RB0LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_0LD---",
   "1RB1RC_1LA1RE_0RD0LC_1LB0RF_1RC0RE_0RE---",
   [2,7,21,4,23,18,6,0,15,13,13,6],
   [1,2,4,5,0,3],[4,2,0,1,5,3],false,true,0,6⟩
theorem edgeValid_g125_f3_t2 : Valid edgeWitness_g125_f3_t2 := by decide

theorem edge_g125_f3_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g125_i2) :
    WeightedBound B m_g125_i3 := by
  have hv : Valid edgeWitness_g125_f3_t2 := edgeValid_g125_f3_t2
  apply valid_weighted_bound edgeWitness_g125_f3_t2 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g125_i3) 0 := by
      simpa [m_g125_i3, edgeWitness_g125_f3_t2, Witness.reverse] using hd
    rw [delaySet_g125_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g125_i2) 0 := by
      rw [delaySet_g125_i2]
      simp
    simpa [m_g125_i2, edgeWitness_g125_f3_t2, Witness.reverse] using hmem
  · change 0 + 1 ≤ 6 + 0
    omega
  · simpa [m_g125_i2, edgeWitness_g125_f3_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 127, edge 1 -> 0. -/
def edgeWitness_g127_f1_t0 : Witness :=
  ⟨"1RB1RE_1LC0RD_1LD1LB_0RE0RF_0RC0RA_---0LB",
   "1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE",
   [2,3,4,5,0,12,19,24,18,14,22,1],
   [4,5,3,0,1,2],[3,0,1,4,5,2],true,false,0,3⟩
theorem edgeValid_g127_f1_t0 : Valid edgeWitness_g127_f1_t0 := by decide

theorem edge_g127_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g127_i0) :
    WeightedBound B m_g127_i1 := by
  have hv : Valid edgeWitness_g127_f1_t0 := edgeValid_g127_f1_t0
  apply valid_weighted_bound edgeWitness_g127_f1_t0 hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g127_i1) 0 := by
      simpa [m_g127_i1, edgeWitness_g127_f1_t0, Witness.reverse] using hd
    rw [delaySet_g127_i1] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g127_i0) 0 := by
      rw [delaySet_g127_i0]
      simp
    simpa [m_g127_i0, edgeWitness_g127_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 2
    omega
  · simpa [m_g127_i0, edgeWitness_g127_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 128, edge 1 -> 0. -/
def edgeWitness_g128_f1_t0 : Witness :=
  ⟨"1RB---_1LC0RE_1RD0LC_0LB0RF_1LD1RD_1RB1RA",
   "1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---",
   [2,9,16,11,20,24,19,4,13,19,20,0],
   [5,1,3,0,4,2],[2,1,3,0,4,5],false,false,1,1⟩
theorem edgeValid_g128_f1_t0 : Valid edgeWitness_g128_f1_t0 := by decide

theorem edge_g128_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g128_i0) :
    WeightedBound B m_g128_i1 := by
  have hv : Valid edgeWitness_g128_f1_t0 := edgeValid_g128_f1_t0
  apply valid_weighted_bound edgeWitness_g128_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g128_i1) 0 := by
      simpa [m_g128_i1, edgeWitness_g128_f1_t0, Witness.reverse] using hd
    rw [delaySet_g128_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g128_i0) 0 := by
      rw [delaySet_g128_i0]
      simp
    simpa [m_g128_i0, edgeWitness_g128_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g128_i0, edgeWitness_g128_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 131, edge 5 -> 4. -/
def edgeWitness_g131_f5_t4 : Witness :=
  ⟨"1RB1RC_1RC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF",
   "1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_1LB1LC",
   [14,9,16,14,0,11,19,6,16,23,13,14],
   [5,0,1,3,2,4],[3,0,1,2,4,5],true,false,2,3⟩
theorem edgeValid_g131_f5_t4 : Valid edgeWitness_g131_f5_t4 := by decide

theorem edge_g131_f5_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g131_i4) :
    WeightedBound B m_g131_i5 := by
  have hv : Valid edgeWitness_g131_f5_t4 := edgeValid_g131_f5_t4
  apply valid_weighted_bound edgeWitness_g131_f5_t4 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g131_i5) 0 := by
      simpa [m_g131_i5, edgeWitness_g131_f5_t4, Witness.reverse] using hd
    rw [delaySet_g131_i5] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g131_i4) 0 := by
      rw [delaySet_g131_i4]
      simp
    simpa [m_g131_i4, edgeWitness_g131_f5_t4, Witness.reverse] using hmem
  · change 2 + 0 ≤ 3 + 0
    omega
  · simpa [m_g131_i4, edgeWitness_g131_f5_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 138, edge 1 -> 0. -/
def edgeWitness_g138_f1_t0 : Witness :=
  ⟨"1RB1RB_1RC1RF_1LD0RA_1LA1LE_1RA0LD_1RE---",
   "1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB",
   [14,9,15,16,23,23,21,2,19,24,22,0],
   [2,4,0,1,3,5],[5,3,2,4,0,1],false,false,52,60⟩
theorem edgeValid_g138_f1_t0 : Valid edgeWitness_g138_f1_t0 := by decide

theorem edge_g138_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g138_i0) :
    WeightedBound B m_g138_i1 := by
  have hv : Valid edgeWitness_g138_f1_t0 := edgeValid_g138_f1_t0
  apply valid_weighted_bound edgeWitness_g138_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g138_i1) 0 := by
      simpa [m_g138_i1, edgeWitness_g138_f1_t0, Witness.reverse] using hd
    rw [delaySet_g138_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g138_i0) 0 := by
      rw [delaySet_g138_i0]
      simp
    simpa [m_g138_i0, edgeWitness_g138_f1_t0, Witness.reverse] using hmem
  · change 52 + 0 ≤ 60 + 0
    omega
  · simpa [m_g138_i0, edgeWitness_g138_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 29 -> 0. -/
def edgeWitness_g139_f29_t0 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LD---",
   "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---",
   [2,9,9,4,23,1,15,6,14,7,7,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g139_f29_t0 : Valid edgeWitness_g139_f29_t0 := by decide

theorem edge_g139_f29_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i29) :
    WeightedBound B m_g139_i0 := by
  have hv : Valid edgeWitness_g139_f29_t0.reverse := reverse_valid edgeWitness_g139_f29_t0 (edgeValid_g139_f29_t0)
  apply valid_weighted_bound edgeWitness_g139_f29_t0.reverse hv B 3 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i0) 0 := by
      simpa [m_g139_i0, edgeWitness_g139_f29_t0, Witness.reverse] using hd
    rw [delaySet_g139_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i29) 0 := by
      rw [delaySet_g139_i29]
      simp
    simpa [m_g139_i29, edgeWitness_g139_f29_t0, Witness.reverse] using hmem
  · change 0 + 3 ≤ 5 + 0
    omega
  · simpa [m_g139_i29, edgeWitness_g139_f29_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 13 -> 1. -/
def edgeWitness_g139_f13_t1 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LC---",
   "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RA---",
   [2,9,9,4,23,1,15,6,14,7,9,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g139_f13_t1 : Valid edgeWitness_g139_f13_t1 := by decide

theorem edge_g139_f13_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i13) :
    WeightedBound B m_g139_i1 := by
  have hv : Valid edgeWitness_g139_f13_t1.reverse := reverse_valid edgeWitness_g139_f13_t1 (edgeValid_g139_f13_t1)
  apply valid_weighted_bound edgeWitness_g139_f13_t1.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i1) 0 := by
      simpa [m_g139_i1, edgeWitness_g139_f13_t1, Witness.reverse] using hd
    rw [delaySet_g139_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i13) 0 := by
      rw [delaySet_g139_i13]
      simp
    simpa [m_g139_i13, edgeWitness_g139_f13_t1, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g139_i13, edgeWitness_g139_f13_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 30 -> 20. -/
def edgeWitness_g139_f30_t20 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RA---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LC---",
   [2,7,9,4,23,1,15,6,14,7,9,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g139_f30_t20 : Valid edgeWitness_g139_f30_t20 := by decide

theorem edge_g139_f30_t20_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i20) :
    WeightedBound B m_g139_i30 := by
  have hv : Valid edgeWitness_g139_f30_t20 := edgeValid_g139_f30_t20
  apply valid_weighted_bound edgeWitness_g139_f30_t20 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i30) 0 := by
      simpa [m_g139_i30, edgeWitness_g139_f30_t20, Witness.reverse] using hd
    rw [delaySet_g139_i30] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i20) 0 := by
      rw [delaySet_g139_i20]
      simp
    simpa [m_g139_i20, edgeWitness_g139_f30_t20, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g139_i20, edgeWitness_g139_f30_t20, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 23 -> 3. -/
def edgeWitness_g139_f23_t3 : Witness :=
  ⟨"1RB0LF_1LC0RF_0RA1LD_0RD0LE_1LA---_0LC0RA",
   "1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---",
   [1,8,21,0,16,11,24,5,12,3,3,19],
   [2,3,5,0,1,4],[3,5,2,4,0,1],true,false,0,5⟩
theorem edgeValid_g139_f23_t3 : Valid edgeWitness_g139_f23_t3 := by decide

theorem edge_g139_f23_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i3) :
    WeightedBound B m_g139_i23 := by
  have hv : Valid edgeWitness_g139_f23_t3 := edgeValid_g139_f23_t3
  apply valid_weighted_bound edgeWitness_g139_f23_t3 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i23) 0 := by
      simpa [m_g139_i23, edgeWitness_g139_f23_t3, Witness.reverse] using hd
    rw [delaySet_g139_i23] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i3) 0 := by
      rw [delaySet_g139_i3]
      simp
    simpa [m_g139_i3, edgeWitness_g139_f23_t3, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g139_i3, edgeWitness_g139_f23_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 10 -> 4. -/
def edgeWitness_g139_f10_t4 : Witness :=
  ⟨"1RB0LD_0LC1RE_1LA0RD_0RB0LD_0LE0RF_1RC---",
   "1RB0LF_1LC0RF_0RA1LD_0RD0LE_1LA---_0LC0RF",
   [1,8,21,0,16,11,24,5,12,5,3,19],
   [3,5,2,4,0,1],[2,3,5,0,1,4],false,true,5,0⟩
theorem edgeValid_g139_f10_t4 : Valid edgeWitness_g139_f10_t4 := by decide

theorem edge_g139_f10_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i10) :
    WeightedBound B m_g139_i4 := by
  have hv : Valid edgeWitness_g139_f10_t4.reverse := reverse_valid edgeWitness_g139_f10_t4 (edgeValid_g139_f10_t4)
  apply valid_weighted_bound edgeWitness_g139_f10_t4.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i4) 0 := by
      simpa [m_g139_i4, edgeWitness_g139_f10_t4, Witness.reverse] using hd
    rw [delaySet_g139_i4] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i10) 0 := by
      rw [delaySet_g139_i10]
      simp
    simpa [m_g139_i10, edgeWitness_g139_f10_t4, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g139_i10, edgeWitness_g139_f10_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 31 -> 5. -/
def edgeWitness_g139_f31_t5 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LC---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1RA---",
   [2,7,9,4,23,1,15,18,14,7,21,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g139_f31_t5 : Valid edgeWitness_g139_f31_t5 := by decide

theorem edge_g139_f31_t5_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i31) :
    WeightedBound B m_g139_i5 := by
  have hv : Valid edgeWitness_g139_f31_t5.reverse := reverse_valid edgeWitness_g139_f31_t5 (edgeValid_g139_f31_t5)
  apply valid_weighted_bound edgeWitness_g139_f31_t5.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i5) 0 := by
      simpa [m_g139_i5, edgeWitness_g139_f31_t5, Witness.reverse] using hd
    rw [delaySet_g139_i5] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i31) 0 := by
      rw [delaySet_g139_i31]
      simp
    simpa [m_g139_i31, edgeWitness_g139_f31_t5, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g139_i31, edgeWitness_g139_f31_t5, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 7 -> 6. -/
def edgeWitness_g139_f7_t6 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LD---",
   "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RE---",
   [2,7,9,4,23,1,15,6,14,7,7,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g139_f7_t6 : Valid edgeWitness_g139_f7_t6 := by decide

theorem edge_g139_f7_t6_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i7) :
    WeightedBound B m_g139_i6 := by
  have hv : Valid edgeWitness_g139_f7_t6.reverse := reverse_valid edgeWitness_g139_f7_t6 (edgeValid_g139_f7_t6)
  apply valid_weighted_bound edgeWitness_g139_f7_t6.reverse hv B 3 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i6) 0 := by
      simpa [m_g139_i6, edgeWitness_g139_f7_t6, Witness.reverse] using hd
    rw [delaySet_g139_i6] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i7) 0 := by
      rw [delaySet_g139_i7]
      simp
    simpa [m_g139_i7, edgeWitness_g139_f7_t6, Witness.reverse] using hmem
  · change 0 + 3 ≤ 5 + 0
    omega
  · simpa [m_g139_i7, edgeWitness_g139_f7_t6, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 26 -> 24. -/
def edgeWitness_g139_f26_t24 : Witness :=
  ⟨"1RB---_1LC0RD_1RF0LD_0RE0LD_0LB1RF_0LF0RA",
   "1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LE_0LD1RB",
   [1,8,21,0,16,11,19,5,12,5,3,19],
   [1,2,3,4,5,0],[3,0,1,2,4,5],false,false,0,3⟩
theorem edgeValid_g139_f26_t24 : Valid edgeWitness_g139_f26_t24 := by decide

theorem edge_g139_f26_t24_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i24) :
    WeightedBound B m_g139_i26 := by
  have hv : Valid edgeWitness_g139_f26_t24 := edgeValid_g139_f26_t24
  apply valid_weighted_bound edgeWitness_g139_f26_t24 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i26) 0 := by
      simpa [m_g139_i26, edgeWitness_g139_f26_t24, Witness.reverse] using hd
    rw [delaySet_g139_i26] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i24) 0 := by
      rw [delaySet_g139_i24]
      simp
    simpa [m_g139_i24, edgeWitness_g139_f26_t24, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g139_i24, edgeWitness_g139_f26_t24, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 27 -> 9. -/
def edgeWitness_g139_f27_t9 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LC---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1RA---",
   [2,9,9,4,23,1,15,18,14,7,21,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g139_f27_t9 : Valid edgeWitness_g139_f27_t9 := by decide

theorem edge_g139_f27_t9_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i27) :
    WeightedBound B m_g139_i9 := by
  have hv : Valid edgeWitness_g139_f27_t9.reverse := reverse_valid edgeWitness_g139_f27_t9 (edgeValid_g139_f27_t9)
  apply valid_weighted_bound edgeWitness_g139_f27_t9.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i9) 0 := by
      simpa [m_g139_i9, edgeWitness_g139_f27_t9, Witness.reverse] using hd
    rw [delaySet_g139_i9] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i27) 0 := by
      rw [delaySet_g139_i27]
      simp
    simpa [m_g139_i27, edgeWitness_g139_f27_t9, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g139_i27, edgeWitness_g139_f27_t9, Witness.reverse] using h

/-- Weighted root-merge transfer for group 139, edge 21 -> 14. -/
def edgeWitness_g139_f21_t14 : Witness :=
  ⟨"1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LD_0LD1RB",
   "1RB---_1LC0RD_1RF0LD_0RE0LB_0LB1RF_0LF0RA",
   [1,8,21,0,16,11,19,5,12,3,3,19],
   [3,0,1,2,4,5],[1,2,3,4,5,0],false,false,3,0⟩
theorem edgeValid_g139_f21_t14 : Valid edgeWitness_g139_f21_t14 := by decide

theorem edge_g139_f21_t14_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g139_i21) :
    WeightedBound B m_g139_i14 := by
  have hv : Valid edgeWitness_g139_f21_t14.reverse := reverse_valid edgeWitness_g139_f21_t14 (edgeValid_g139_f21_t14)
  apply valid_weighted_bound edgeWitness_g139_f21_t14.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g139_i14) 0 := by
      simpa [m_g139_i14, edgeWitness_g139_f21_t14, Witness.reverse] using hd
    rw [delaySet_g139_i14] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g139_i21) 0 := by
      rw [delaySet_g139_i21]
      simp
    simpa [m_g139_i21, edgeWitness_g139_f21_t14, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g139_i21, edgeWitness_g139_f21_t14, Witness.reverse] using h

/-- Weighted root-merge transfer for group 140, edge 1 -> 0. -/
def edgeWitness_g140_f1_t0 : Witness :=
  ⟨"1RB---_1LC0RC_1LD0RB_1RC0LE_1LF1LE_1LC1LA",
   "1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---",
   [14,8,15,7,20,4,17,16,14,18,19,0],
   [5,0,1,2,3,4],[1,2,0,3,4,5],false,true,4,0⟩
theorem edgeValid_g140_f1_t0 : Valid edgeWitness_g140_f1_t0 := by decide

theorem edge_g140_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g140_i1) :
    WeightedBound B m_g140_i0 := by
  have hv : Valid edgeWitness_g140_f1_t0.reverse := reverse_valid edgeWitness_g140_f1_t0 (edgeValid_g140_f1_t0)
  apply valid_weighted_bound edgeWitness_g140_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g140_i0) 0 := by
      simpa [m_g140_i0, edgeWitness_g140_f1_t0, Witness.reverse] using hd
    rw [delaySet_g140_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g140_i1) 0 := by
      rw [delaySet_g140_i1]
      simp
    simpa [m_g140_i1, edgeWitness_g140_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 4 + 0
    omega
  · simpa [m_g140_i1, edgeWitness_g140_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 141, edge 1 -> 0. -/
def edgeWitness_g141_f1_t0 : Witness :=
  ⟨"1RB0LD_1LC0RC_1RD1LA_1RB1RE_0LC1RF_---1RA",
   "1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD",
   [2,21,22,17,0,23,24,19,24,4,14,8],
   [4,5,1,3,0,2],[3,5,1,4,0,2],false,false,1,1⟩
theorem edgeValid_g141_f1_t0 : Valid edgeWitness_g141_f1_t0 := by decide

theorem edge_g141_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g141_i0) :
    WeightedBound B m_g141_i1 := by
  have hv : Valid edgeWitness_g141_f1_t0 := edgeValid_g141_f1_t0
  apply valid_weighted_bound edgeWitness_g141_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g141_i1) 0 := by
      simpa [m_g141_i1, edgeWitness_g141_f1_t0, Witness.reverse] using hd
    rw [delaySet_g141_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g141_i0) 0 := by
      rw [delaySet_g141_i0]
      simp
    simpa [m_g141_i0, edgeWitness_g141_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g141_i0, edgeWitness_g141_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 142, edge 1 -> 0. -/
def edgeWitness_g142_f1_t0 : Witness :=
  ⟨"1RB0RA_0LC0RC_1RE1LD_1LC1LF_---1RF_1RA0LD",
   "1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB",
   [2,8,21,16,0,23,14,17,24,4,19,12],
   [5,0,1,3,2,4],[3,1,2,4,5,0],false,true,79,114⟩
theorem edgeValid_g142_f1_t0 : Valid edgeWitness_g142_f1_t0 := by decide

theorem edge_g142_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g142_i0) :
    WeightedBound B m_g142_i1 := by
  have hv : Valid edgeWitness_g142_f1_t0 := edgeValid_g142_f1_t0
  apply valid_weighted_bound edgeWitness_g142_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g142_i1) 0 := by
      simpa [m_g142_i1, edgeWitness_g142_f1_t0, Witness.reverse] using hd
    rw [delaySet_g142_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g142_i0) 0 := by
      rw [delaySet_g142_i0]
      simp
    simpa [m_g142_i0, edgeWitness_g142_f1_t0, Witness.reverse] using hmem
  · change 79 + 0 ≤ 114 + 0
    omega
  · simpa [m_g142_i0, edgeWitness_g142_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 146, edge 2 -> 0. -/
def edgeWitness_g146_f2_t0 : Witness :=
  ⟨"1RB1LF_0RC1LF_0RD0LE_1LD0LA_1RB0LE_---1LE",
   "1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA",
   [2,9,20,10,17,9,17,24,1,24,0,21],
   [3,4,0,1,2,5],[2,4,0,1,3,5],true,true,1,1⟩
theorem edgeValid_g146_f2_t0 : Valid edgeWitness_g146_f2_t0 := by decide

theorem edge_g146_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g146_i0) :
    WeightedBound B m_g146_i2 := by
  have hv : Valid edgeWitness_g146_f2_t0 := edgeValid_g146_f2_t0
  apply valid_weighted_bound edgeWitness_g146_f2_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g146_i2) 0 := by
      simpa [m_g146_i2, edgeWitness_g146_f2_t0, Witness.reverse] using hd
    rw [delaySet_g146_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g146_i0) 0 := by
      rw [delaySet_g146_i0]
      simp
    simpa [m_g146_i0, edgeWitness_g146_f2_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g146_i0, edgeWitness_g146_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 146, edge 4 -> 1. -/
def edgeWitness_g146_f4_t1 : Witness :=
  ⟨"1RB0LA_0RC1LF_0RD0LE_1LD0LE_1RB1LF_---1LA",
   "1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF",
   [2,9,20,9,16,23,1,23,0,24,16,12],
   [5,3,0,1,2,4],[2,3,0,1,4,5],true,true,1,1⟩
theorem edgeValid_g146_f4_t1 : Valid edgeWitness_g146_f4_t1 := by decide

theorem edge_g146_f4_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g146_i1) :
    WeightedBound B m_g146_i4 := by
  have hv : Valid edgeWitness_g146_f4_t1 := edgeValid_g146_f4_t1
  apply valid_weighted_bound edgeWitness_g146_f4_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g146_i4) 0 := by
      simpa [m_g146_i4, edgeWitness_g146_f4_t1, Witness.reverse] using hd
    rw [delaySet_g146_i4] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g146_i1) 0 := by
      rw [delaySet_g146_i1]
      simp
    simpa [m_g146_i1, edgeWitness_g146_f4_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g146_i1, edgeWitness_g146_f4_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 146, edge 5 -> 3. -/
def edgeWitness_g146_f5_t3 : Witness :=
  ⟨"1RB1LE_0RC1LE_0RD1LC_1LD0LA_---1LF_1RB0LF",
   "1RB0LA_0RC1LF_0RD1LC_1LD0LE_1RB1LF_---1LA",
   [2,19,20,9,16,23,1,23,0,24,16,12],
   [2,3,0,1,4,5],[5,3,0,1,2,4],true,true,1,1⟩
theorem edgeValid_g146_f5_t3 : Valid edgeWitness_g146_f5_t3 := by decide

theorem edge_g146_f5_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g146_i3) :
    WeightedBound B m_g146_i5 := by
  have hv : Valid edgeWitness_g146_f5_t3 := edgeValid_g146_f5_t3
  apply valid_weighted_bound edgeWitness_g146_f5_t3 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g146_i5) 0 := by
      simpa [m_g146_i5, edgeWitness_g146_f5_t3, Witness.reverse] using hd
    rw [delaySet_g146_i5] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g146_i3) 0 := by
      rw [delaySet_g146_i3]
      simp
    simpa [m_g146_i3, edgeWitness_g146_f5_t3, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g146_i3, edgeWitness_g146_f5_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 150, edge 1 -> 0. -/
def edgeWitness_g150_f1_t0 : Witness :=
  ⟨"1RB1LE_0LC0RF_1RD0LB_1RE0RB_1RA0RC_1LB---",
   "1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---",
   [2,9,22,1,13,0,23,7,24,8,19,17],
   [5,0,1,3,4,2],[1,3,4,5,0,2],false,false,4,0⟩
theorem edgeValid_g150_f1_t0 : Valid edgeWitness_g150_f1_t0 := by decide

theorem edge_g150_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g150_i1) :
    WeightedBound B m_g150_i0 := by
  have hv : Valid edgeWitness_g150_f1_t0.reverse := reverse_valid edgeWitness_g150_f1_t0 (edgeValid_g150_f1_t0)
  apply valid_weighted_bound edgeWitness_g150_f1_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g150_i0) 0 := by
      simpa [m_g150_i0, edgeWitness_g150_f1_t0, Witness.reverse] using hd
    rw [delaySet_g150_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g150_i1) 0 := by
      rw [delaySet_g150_i1]
      simp
    simpa [m_g150_i1, edgeWitness_g150_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 4 + 0
    omega
  · simpa [m_g150_i1, edgeWitness_g150_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 167, edge 1 -> 0. -/
def edgeWitness_g167_f1_t0 : Witness :=
  ⟨"1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_0RB---",
   "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---",
   [2,0,21,16,23,9,18,2,14,23,14,1],
   [5,1,2,4,3,0],[4,1,2,3,5,0],true,true,1,1⟩
theorem edgeValid_g167_f1_t0 : Valid edgeWitness_g167_f1_t0 := by decide

theorem edge_g167_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g167_i0) :
    WeightedBound B m_g167_i1 := by
  have hv : Valid edgeWitness_g167_f1_t0 := edgeValid_g167_f1_t0
  apply valid_weighted_bound edgeWitness_g167_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g167_i1) 0 := by
      simpa [m_g167_i1, edgeWitness_g167_f1_t0, Witness.reverse] using hd
    rw [delaySet_g167_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g167_i0) 0 := by
      rw [delaySet_g167_i0]
      simp
    simpa [m_g167_i0, edgeWitness_g167_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g167_i0, edgeWitness_g167_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 173, edge 1 -> 0. -/
def edgeWitness_g173_f1_t0 : Witness :=
  ⟨"1RB---_0LC0RF_1LA0LD_1LE0RC_1LB1LD_1RB1RF",
   "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---",
   [2,9,16,5,19,21,19,0,18,8,13,17],
   [3,0,1,4,5,2],[2,0,1,4,5,3],false,false,1,1⟩
theorem edgeValid_g173_f1_t0 : Valid edgeWitness_g173_f1_t0 := by decide

theorem edge_g173_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g173_i0) :
    WeightedBound B m_g173_i1 := by
  have hv : Valid edgeWitness_g173_f1_t0 := edgeValid_g173_f1_t0
  apply valid_weighted_bound edgeWitness_g173_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g173_i1) 0 := by
      simpa [m_g173_i1, edgeWitness_g173_f1_t0, Witness.reverse] using hd
    rw [delaySet_g173_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g173_i0) 0 := by
      rw [delaySet_g173_i0]
      simp
    simpa [m_g173_i0, edgeWitness_g173_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g173_i0, edgeWitness_g173_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 173, edge 2 -> 0. -/
def edgeWitness_g173_f2_t0 : Witness :=
  ⟨"1RB0LD_1RC1RA_0RD0LF_1RE0RA_1LC---_1LC1LF",
   "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---",
   [2,9,16,5,19,21,19,0,18,8,13,17],
   [4,5,0,1,3,2],[2,0,1,4,5,3],true,false,0,3⟩
theorem edgeValid_g173_f2_t0 : Valid edgeWitness_g173_f2_t0 := by decide

theorem edge_g173_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g173_i0) :
    WeightedBound B m_g173_i2 := by
  have hv : Valid edgeWitness_g173_f2_t0 := edgeValid_g173_f2_t0
  apply valid_weighted_bound edgeWitness_g173_f2_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g173_i2) 0 := by
      simpa [m_g173_i2, edgeWitness_g173_f2_t0, Witness.reverse] using hd
    rw [delaySet_g173_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g173_i0) 0 := by
      rw [delaySet_g173_i0]
      simp
    simpa [m_g173_i0, edgeWitness_g173_f2_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g173_i0, edgeWitness_g173_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 176, edge 1 -> 0. -/
def edgeWitness_g176_f1_t0 : Witness :=
  ⟨"1RB0RD_1RC1LA_0LD0RE_1RF0LC_1LC---_1RA0RC",
   "1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE",
   [2,9,22,1,13,0,23,7,24,8,19,17],
   [4,5,0,1,2,3],[2,0,1,3,4,5],false,true,5,0⟩
theorem edgeValid_g176_f1_t0 : Valid edgeWitness_g176_f1_t0 := by decide

theorem edge_g176_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g176_i1) :
    WeightedBound B m_g176_i0 := by
  have hv : Valid edgeWitness_g176_f1_t0.reverse := reverse_valid edgeWitness_g176_f1_t0 (edgeValid_g176_f1_t0)
  apply valid_weighted_bound edgeWitness_g176_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g176_i0) 0 := by
      simpa [m_g176_i0, edgeWitness_g176_f1_t0, Witness.reverse] using hd
    rw [delaySet_g176_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g176_i1) 0 := by
      rw [delaySet_g176_i1]
      simp
    simpa [m_g176_i1, edgeWitness_g176_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 5 + 0
    omega
  · simpa [m_g176_i1, edgeWitness_g176_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 177, edge 1 -> 0. -/
def edgeWitness_g177_f1_t0 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---",
   [2,9,10,5,2,0,24,1,16,24,14,7],
   [3,5,1,4,0,2],[5,1,3,0,4,2],false,true,0,5⟩
theorem edgeValid_g177_f1_t0 : Valid edgeWitness_g177_f1_t0 := by decide

theorem edge_g177_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g177_i0) :
    WeightedBound B m_g177_i1 := by
  have hv : Valid edgeWitness_g177_f1_t0 := edgeValid_g177_f1_t0
  apply valid_weighted_bound edgeWitness_g177_f1_t0 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g177_i1) 0 := by
      simpa [m_g177_i1, edgeWitness_g177_f1_t0, Witness.reverse] using hd
    rw [delaySet_g177_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g177_i0) 0 := by
      rw [delaySet_g177_i0]
      simp
    simpa [m_g177_i0, edgeWitness_g177_f1_t0, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g177_i0, edgeWitness_g177_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 177, edge 6 -> 2. -/
def edgeWitness_g177_f6_t2 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1LA_0RA---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC1RF_0LB---",
   [2,9,16,11,20,16,19,5,7,18,10,0],
   [3,0,1,4,2,5],[1,3,0,2,4,5],false,true,5,0⟩
theorem edgeValid_g177_f6_t2 : Valid edgeWitness_g177_f6_t2 := by decide

theorem edge_g177_f6_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g177_i6) :
    WeightedBound B m_g177_i2 := by
  have hv : Valid edgeWitness_g177_f6_t2.reverse := reverse_valid edgeWitness_g177_f6_t2 (edgeValid_g177_f6_t2)
  apply valid_weighted_bound edgeWitness_g177_f6_t2.reverse hv B 2 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g177_i2) 0 := by
      simpa [m_g177_i2, edgeWitness_g177_f6_t2, Witness.reverse] using hd
    rw [delaySet_g177_i2] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g177_i6) 0 := by
      rw [delaySet_g177_i6]
      simp
    simpa [m_g177_i6, edgeWitness_g177_f6_t2, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 1
    omega
  · simpa [m_g177_i6, edgeWitness_g177_f6_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 177, edge 7 -> 4. -/
def edgeWitness_g177_f7_t4 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_1RB---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_1LA---",
   [2,9,10,5,24,0,24,1,16,24,14,7],
   [3,5,1,4,0,2],[5,1,3,0,4,2],false,true,0,5⟩
theorem edgeValid_g177_f7_t4 : Valid edgeWitness_g177_f7_t4 := by decide

theorem edge_g177_f7_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g177_i4) :
    WeightedBound B m_g177_i7 := by
  have hv : Valid edgeWitness_g177_f7_t4 := edgeValid_g177_f7_t4
  apply valid_weighted_bound edgeWitness_g177_f7_t4 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g177_i7) 0 := by
      simpa [m_g177_i7, edgeWitness_g177_f7_t4, Witness.reverse] using hd
    rw [delaySet_g177_i7] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g177_i4) 0 := by
      rw [delaySet_g177_i4]
      simp
    simpa [m_g177_i4, edgeWitness_g177_f7_t4, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g177_i4, edgeWitness_g177_f7_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 177, edge 13 -> 4. -/
def edgeWitness_g177_f13_t4 : Witness :=
  ⟨"1RB---_1LC0RF_0RE0LD_1LE1RB_1RB0LF_0LC0RA",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_1LA---",
   [2,9,10,5,24,0,24,1,16,24,14,7],
   [2,5,1,4,3,0],[5,1,3,0,4,2],false,true,1,6⟩
theorem edgeValid_g177_f13_t4 : Valid edgeWitness_g177_f13_t4 := by decide

theorem edge_g177_f13_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g177_i4) :
    WeightedBound B m_g177_i13 := by
  have hv : Valid edgeWitness_g177_f13_t4 := edgeValid_g177_f13_t4
  apply valid_weighted_bound edgeWitness_g177_f13_t4 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g177_i13) 0 := by
      simpa [m_g177_i13, edgeWitness_g177_f13_t4, Witness.reverse] using hd
    rw [delaySet_g177_i13] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g177_i4) 0 := by
      rw [delaySet_g177_i4]
      simp
    simpa [m_g177_i4, edgeWitness_g177_f13_t4, Witness.reverse] using hmem
  · change 1 + 0 ≤ 6 + 0
    omega
  · simpa [m_g177_i4, edgeWitness_g177_f13_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 177, edge 15 -> 10. -/
def edgeWitness_g177_f15_t10 : Witness :=
  ⟨"1RB0LB_0LC0RE_0RE0LD_1LA1RF_1RF---_1LC0RB",
   "1RB1LE_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA",
   [2,9,9,4,23,0,18,23,14,7,19,1],
   [5,0,1,3,2,4],[3,5,0,2,4,1],false,true,3,0⟩
theorem edgeValid_g177_f15_t10 : Valid edgeWitness_g177_f15_t10 := by decide

theorem edge_g177_f15_t10_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g177_i15) :
    WeightedBound B m_g177_i10 := by
  have hv : Valid edgeWitness_g177_f15_t10.reverse := reverse_valid edgeWitness_g177_f15_t10 (edgeValid_g177_f15_t10)
  apply valid_weighted_bound edgeWitness_g177_f15_t10.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g177_i10) 0 := by
      simpa [m_g177_i10, edgeWitness_g177_f15_t10, Witness.reverse] using hd
    rw [delaySet_g177_i10] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g177_i15) 0 := by
      rw [delaySet_g177_i15]
      simp
    simpa [m_g177_i15, edgeWitness_g177_f15_t10, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g177_i15, edgeWitness_g177_f15_t10, Witness.reverse] using h

/-- Weighted root-merge transfer for group 188, edge 3 -> 2. -/
def edgeWitness_g188_f3_t2 : Witness :=
  ⟨"1RB---_0RC0RB_1LD0RE_0LE1LA_1LF0LB_1RB0LC",
   "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RB---",
   [2,1,21,4,10,23,24,7,13,0,13,8],
   [4,0,1,2,3,5],[5,0,1,2,3,4],true,true,1,1⟩
theorem edgeValid_g188_f3_t2 : Valid edgeWitness_g188_f3_t2 := by decide

theorem edge_g188_f3_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g188_i2) :
    WeightedBound B m_g188_i3 := by
  have hv : Valid edgeWitness_g188_f3_t2 := edgeValid_g188_f3_t2
  apply valid_weighted_bound edgeWitness_g188_f3_t2 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g188_i3) 0 := by
      simpa [m_g188_i3, edgeWitness_g188_f3_t2, Witness.reverse] using hd
    rw [delaySet_g188_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g188_i2) 0 := by
      rw [delaySet_g188_i2]
      simp
    simpa [m_g188_i2, edgeWitness_g188_f3_t2, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g188_i2, edgeWitness_g188_f3_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 191, edge 1 -> 0. -/
def edgeWitness_g191_f1_t0 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RC---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---",
   [2,7,9,4,23,1,15,18,14,7,15,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g191_f1_t0 : Valid edgeWitness_g191_f1_t0 := by decide

theorem edge_g191_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g191_i1) :
    WeightedBound B m_g191_i0 := by
  have hv : Valid edgeWitness_g191_f1_t0.reverse := reverse_valid edgeWitness_g191_f1_t0 (edgeValid_g191_f1_t0)
  apply valid_weighted_bound edgeWitness_g191_f1_t0.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g191_i0) 0 := by
      simpa [m_g191_i0, edgeWitness_g191_f1_t0, Witness.reverse] using hd
    rw [delaySet_g191_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g191_i1) 0 := by
      rw [delaySet_g191_i1]
      simp
    simpa [m_g191_i1, edgeWitness_g191_f1_t0, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g191_i1, edgeWitness_g191_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 191, edge 3 -> 2. -/
def edgeWitness_g191_f3_t2 : Witness :=
  ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RB---",
   "1RB---_1LC0RD_1RE0LD_0RE0LD_0LB0RF_1RB1RA",
   [2,7,9,4,23,1,15,18,14,7,15,0],
   [3,2,4,0,1,5],[5,2,4,0,1,3],true,true,1,1⟩
theorem edgeValid_g191_f3_t2 : Valid edgeWitness_g191_f3_t2 := by decide

theorem edge_g191_f3_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g191_i2) :
    WeightedBound B m_g191_i3 := by
  have hv : Valid edgeWitness_g191_f3_t2 := edgeValid_g191_f3_t2
  apply valid_weighted_bound edgeWitness_g191_f3_t2 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g191_i3) 0 := by
      simpa [m_g191_i3, edgeWitness_g191_f3_t2, Witness.reverse] using hd
    rw [delaySet_g191_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g191_i2) 0 := by
      rw [delaySet_g191_i2]
      simp
    simpa [m_g191_i2, edgeWitness_g191_f3_t2, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g191_i2, edgeWitness_g191_f3_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 19 -> 0. -/
def edgeWitness_g192_f19_t0 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RD---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---",
   [2,9,9,4,23,1,15,18,14,7,1,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g192_f19_t0 : Valid edgeWitness_g192_f19_t0 := by decide

theorem edge_g192_f19_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i19) :
    WeightedBound B m_g192_i0 := by
  have hv : Valid edgeWitness_g192_f19_t0.reverse := reverse_valid edgeWitness_g192_f19_t0 (edgeValid_g192_f19_t0)
  apply valid_weighted_bound edgeWitness_g192_f19_t0.reverse hv B 3 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i0) 0 := by
      simpa [m_g192_i0, edgeWitness_g192_f19_t0, Witness.reverse] using hd
    rw [delaySet_g192_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i19) 0 := by
      rw [delaySet_g192_i19]
      simp
    simpa [m_g192_i19, edgeWitness_g192_f19_t0, Witness.reverse] using hmem
  · change 0 + 3 ≤ 5 + 0
    omega
  · simpa [m_g192_i19, edgeWitness_g192_f19_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 6 -> 1. -/
def edgeWitness_g192_f6_t1 : Witness :=
  ⟨"1RB---_1LC0LA_1RF0LD_0LE0RC_0RC0LB_1LE0RD",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LE---",
   [2,9,9,4,23,1,15,6,14,7,22,0],
   [5,3,2,0,1,4],[4,1,2,0,3,5],false,true,40,25⟩
theorem edgeValid_g192_f6_t1 : Valid edgeWitness_g192_f6_t1 := by decide

theorem edge_g192_f6_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i6) :
    WeightedBound B m_g192_i1 := by
  have hv : Valid edgeWitness_g192_f6_t1.reverse := reverse_valid edgeWitness_g192_f6_t1 (edgeValid_g192_f6_t1)
  apply valid_weighted_bound edgeWitness_g192_f6_t1.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i1) 0 := by
      simpa [m_g192_i1, edgeWitness_g192_f6_t1, Witness.reverse] using hd
    rw [delaySet_g192_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i6) 0 := by
      rw [delaySet_g192_i6]
      simp
    simpa [m_g192_i6, edgeWitness_g192_f6_t1, Witness.reverse] using hmem
  · change 25 + 0 ≤ 40 + 0
    omega
  · simpa [m_g192_i6, edgeWitness_g192_f6_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 17 -> 1. -/
def edgeWitness_g192_f17_t1 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_1RD---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LE---",
   [2,9,9,4,23,1,15,6,14,7,22,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g192_f17_t1 : Valid edgeWitness_g192_f17_t1 := by decide

theorem edge_g192_f17_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i1) :
    WeightedBound B m_g192_i17 := by
  have hv : Valid edgeWitness_g192_f17_t1 := edgeValid_g192_f17_t1
  apply valid_weighted_bound edgeWitness_g192_f17_t1 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i17) 0 := by
      simpa [m_g192_i17, edgeWitness_g192_f17_t1, Witness.reverse] using hd
    rw [delaySet_g192_i17] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i1) 0 := by
      rw [delaySet_g192_i1]
      simp
    simpa [m_g192_i1, edgeWitness_g192_f17_t1, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g192_i1, edgeWitness_g192_f17_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 25 -> 11. -/
def edgeWitness_g192_f25_t11 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LE---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RD---",
   [2,7,9,4,23,1,15,18,14,7,1,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g192_f25_t11 : Valid edgeWitness_g192_f25_t11 := by decide

theorem edge_g192_f25_t11_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i11) :
    WeightedBound B m_g192_i25 := by
  have hv : Valid edgeWitness_g192_f25_t11 := edgeValid_g192_f25_t11
  apply valid_weighted_bound edgeWitness_g192_f25_t11 hv B 3 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i25) 0 := by
      simpa [m_g192_i25, edgeWitness_g192_f25_t11, Witness.reverse] using hd
    rw [delaySet_g192_i25] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i11) 0 := by
      rw [delaySet_g192_i11]
      simp
    simpa [m_g192_i11, edgeWitness_g192_f25_t11, Witness.reverse] using hmem
  · change 0 + 3 ≤ 5 + 0
    omega
  · simpa [m_g192_i11, edgeWitness_g192_f25_t11, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 15 -> 3. -/
def edgeWitness_g192_f15_t3 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_1RD---",
   "1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD",
   [2,7,9,4,23,1,15,6,14,7,22,0],
   [2,4,1,3,0,5],[5,3,2,0,1,4],false,false,20,44⟩
theorem edgeValid_g192_f15_t3 : Valid edgeWitness_g192_f15_t3 := by decide

theorem edge_g192_f15_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i3) :
    WeightedBound B m_g192_i15 := by
  have hv : Valid edgeWitness_g192_f15_t3 := edgeValid_g192_f15_t3
  apply valid_weighted_bound edgeWitness_g192_f15_t3 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i15) 0 := by
      simpa [m_g192_i15, edgeWitness_g192_f15_t3, Witness.reverse] using hd
    rw [delaySet_g192_i15] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i3) 0 := by
      rw [delaySet_g192_i3]
      simp
    simpa [m_g192_i3, edgeWitness_g192_f15_t3, Witness.reverse] using hmem
  · change 20 + 2 ≤ 44 + 0
    omega
  · simpa [m_g192_i3, edgeWitness_g192_f15_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 24 -> 15. -/
def edgeWitness_g192_f24_t15 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LE---",
   "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_1RD---",
   [2,7,9,4,23,1,15,6,14,7,22,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g192_f24_t15 : Valid edgeWitness_g192_f24_t15 := by decide

theorem edge_g192_f24_t15_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i24) :
    WeightedBound B m_g192_i15 := by
  have hv : Valid edgeWitness_g192_f24_t15.reverse := reverse_valid edgeWitness_g192_f24_t15 (edgeValid_g192_f24_t15)
  apply valid_weighted_bound edgeWitness_g192_f24_t15.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i15) 0 := by
      simpa [m_g192_i15, edgeWitness_g192_f24_t15, Witness.reverse] using hd
    rw [delaySet_g192_i15] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i24) 0 := by
      rw [delaySet_g192_i24]
      simp
    simpa [m_g192_i24, edgeWitness_g192_f24_t15, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g192_i24, edgeWitness_g192_f24_t15, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 22 -> 4. -/
def edgeWitness_g192_f22_t4 : Witness :=
  ⟨"1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB",
   "1RB0RD_1LC0RE_1RF0LD_1LA1LF_0LC0RA_0LE---",
   [2,9,22,5,24,11,1,0,15,16,14,7],
   [1,3,0,2,5,4],[2,5,1,4,0,3],false,false,3,0⟩
theorem edgeValid_g192_f22_t4 : Valid edgeWitness_g192_f22_t4 := by decide

theorem edge_g192_f22_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i22) :
    WeightedBound B m_g192_i4 := by
  have hv : Valid edgeWitness_g192_f22_t4.reverse := reverse_valid edgeWitness_g192_f22_t4 (edgeValid_g192_f22_t4)
  apply valid_weighted_bound edgeWitness_g192_f22_t4.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i4) 0 := by
      simpa [m_g192_i4, edgeWitness_g192_f22_t4, Witness.reverse] using hd
    rw [delaySet_g192_i4] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g192_i22) 0 := by
      rw [delaySet_g192_i22]
      simp
    simpa [m_g192_i22, edgeWitness_g192_f22_t4, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 2
    omega
  · simpa [m_g192_i22, edgeWitness_g192_f22_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 23 -> 5. -/
def edgeWitness_g192_f23_t5 : Witness :=
  ⟨"1RB0LF_0LC---_0LA0RD_1RE0LC_1LA0RC_1LD1LB",
   "1RB0LE_1LC0RE_1RF0LD_1LA1LF_0LC0RA_0LE---",
   [2,9,22,5,24,1,1,0,15,16,14,7],
   [1,3,0,2,5,4],[2,5,1,4,0,3],false,false,3,0⟩
theorem edgeValid_g192_f23_t5 : Valid edgeWitness_g192_f23_t5 := by decide

theorem edge_g192_f23_t5_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i23) :
    WeightedBound B m_g192_i5 := by
  have hv : Valid edgeWitness_g192_f23_t5.reverse := reverse_valid edgeWitness_g192_f23_t5 (edgeValid_g192_f23_t5)
  apply valid_weighted_bound edgeWitness_g192_f23_t5.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i5) 0 := by
      simpa [m_g192_i5, edgeWitness_g192_f23_t5, Witness.reverse] using hd
    rw [delaySet_g192_i5] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g192_i23) 0 := by
      rw [delaySet_g192_i23]
      simp
    simpa [m_g192_i23, edgeWitness_g192_f23_t5, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 2
    omega
  · simpa [m_g192_i23, edgeWitness_g192_f23_t5, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 16 -> 7. -/
def edgeWitness_g192_f16_t7 : Witness :=
  ⟨"1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LE_0RE---",
   "1RB1RF_1LC0LA_1RE0LD_0RE0LD_0LB0RA_0RD---",
   [2,7,9,4,23,10,15,18,14,7,1,0],
   [4,1,2,3,0,5],[3,2,4,0,1,5],true,true,3,0⟩
theorem edgeValid_g192_f16_t7 : Valid edgeWitness_g192_f16_t7 := by decide

theorem edge_g192_f16_t7_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i16) :
    WeightedBound B m_g192_i7 := by
  have hv : Valid edgeWitness_g192_f16_t7.reverse := reverse_valid edgeWitness_g192_f16_t7 (edgeValid_g192_f16_t7)
  apply valid_weighted_bound edgeWitness_g192_f16_t7.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i7) 0 := by
      simpa [m_g192_i7, edgeWitness_g192_f16_t7, Witness.reverse] using hd
    rw [delaySet_g192_i7] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i16) 0 := by
      rw [delaySet_g192_i16]
      simp
    simpa [m_g192_i16, edgeWitness_g192_f16_t7, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g192_i16, edgeWitness_g192_f16_t7, Witness.reverse] using h

/-- Weighted root-merge transfer for group 192, edge 20 -> 9. -/
def edgeWitness_g192_f20_t9 : Witness :=
  ⟨"1RB1RF_1LC0LA_1RE0LD_0RE0LB_0LB0RA_0RD---",
   "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LC_0RE---",
   [2,9,9,4,23,10,15,18,14,7,1,0],
   [3,2,4,0,1,5],[4,1,2,3,0,5],true,true,0,3⟩
theorem edgeValid_g192_f20_t9 : Valid edgeWitness_g192_f20_t9 := by decide

theorem edge_g192_f20_t9_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g192_i9) :
    WeightedBound B m_g192_i20 := by
  have hv : Valid edgeWitness_g192_f20_t9 := edgeValid_g192_f20_t9
  apply valid_weighted_bound edgeWitness_g192_f20_t9 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g192_i20) 0 := by
      simpa [m_g192_i20, edgeWitness_g192_f20_t9, Witness.reverse] using hd
    rw [delaySet_g192_i20] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g192_i9) 0 := by
      rw [delaySet_g192_i9]
      simp
    simpa [m_g192_i9, edgeWitness_g192_f20_t9, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g192_i9, edgeWitness_g192_f20_t9, Witness.reverse] using h

/-- Weighted root-merge transfer for group 195, edge 3 -> 0. -/
def edgeWitness_g195_f3_t0 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RD---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---",
   [2,7,9,4,23,1,15,18,14,7,13,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g195_f3_t0 : Valid edgeWitness_g195_f3_t0 := by decide

theorem edge_g195_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g195_i3) :
    WeightedBound B m_g195_i0 := by
  have hv : Valid edgeWitness_g195_f3_t0.reverse := reverse_valid edgeWitness_g195_f3_t0 (edgeValid_g195_f3_t0)
  apply valid_weighted_bound edgeWitness_g195_f3_t0.reverse hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g195_i0) 0 := by
      simpa [m_g195_i0, edgeWitness_g195_f3_t0, Witness.reverse] using hd
    rw [delaySet_g195_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g195_i3) 0 := by
      rw [delaySet_g195_i3]
      simp
    simpa [m_g195_i3, edgeWitness_g195_f3_t0, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g195_i3, edgeWitness_g195_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 195, edge 2 -> 1. -/
def edgeWitness_g195_f2_t1 : Witness :=
  ⟨"1RB---_0RC0LB_0LD0RF_1LE0RB_1RC0LB_1RD1RA",
   "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RD---",
   [2,7,9,4,23,1,15,18,14,7,13,0],
   [5,0,1,2,4,3],[3,2,4,0,1,5],true,true,3,1⟩
theorem edgeValid_g195_f2_t1 : Valid edgeWitness_g195_f2_t1 := by decide

theorem edge_g195_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g195_i2) :
    WeightedBound B m_g195_i1 := by
  have hv : Valid edgeWitness_g195_f2_t1.reverse := reverse_valid edgeWitness_g195_f2_t1 (edgeValid_g195_f2_t1)
  apply valid_weighted_bound edgeWitness_g195_f2_t1.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g195_i1) 0 := by
      simpa [m_g195_i1, edgeWitness_g195_f2_t1, Witness.reverse] using hd
    rw [delaySet_g195_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g195_i2) 0 := by
      rw [delaySet_g195_i2]
      simp
    simpa [m_g195_i2, edgeWitness_g195_f2_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 3 + 0
    omega
  · simpa [m_g195_i2, edgeWitness_g195_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 201, edge 1 -> 0. -/
def edgeWitness_g201_f1_t0 : Witness :=
  ⟨"1RB---_0LC1RD_1LD0LC_1RE0LF_0RF0RD_1LC0RA",
   "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB",
   [2,3,22,5,13,8,21,10,18,0,10,15],
   [4,5,3,2,0,1],[3,2,0,1,4,5],true,false,3,0⟩
theorem edgeValid_g201_f1_t0 : Valid edgeWitness_g201_f1_t0 := by decide

theorem edge_g201_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g201_i1) :
    WeightedBound B m_g201_i0 := by
  have hv : Valid edgeWitness_g201_f1_t0.reverse := reverse_valid edgeWitness_g201_f1_t0 (edgeValid_g201_f1_t0)
  apply valid_weighted_bound edgeWitness_g201_f1_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g201_i0) 0 := by
      simpa [m_g201_i0, edgeWitness_g201_f1_t0, Witness.reverse] using hd
    rw [delaySet_g201_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g201_i1) 0 := by
      rw [delaySet_g201_i1]
      simp
    simpa [m_g201_i1, edgeWitness_g201_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 3 + 0
    omega
  · simpa [m_g201_i1, edgeWitness_g201_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 203, edge 2 -> 0. -/
def edgeWitness_g203_f2_t0 : Witness :=
  ⟨"1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB",
   "1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD",
   [14,3,16,5,13,20,24,13,0,12,20,24],
   [3,5,1,0,2,4],[0,1,3,5,2,4],false,true,83,70⟩
theorem edgeValid_g203_f2_t0 : Valid edgeWitness_g203_f2_t0 := by decide

theorem edge_g203_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g203_i2) :
    WeightedBound B m_g203_i0 := by
  have hv : Valid edgeWitness_g203_f2_t0.reverse := reverse_valid edgeWitness_g203_f2_t0 (edgeValid_g203_f2_t0)
  apply valid_weighted_bound edgeWitness_g203_f2_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g203_i0) 0 := by
      simpa [m_g203_i0, edgeWitness_g203_f2_t0, Witness.reverse] using hd
    rw [delaySet_g203_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g203_i2) 0 := by
      rw [delaySet_g203_i2]
      simp
    simpa [m_g203_i2, edgeWitness_g203_f2_t0, Witness.reverse] using hmem
  · change 70 + 0 ≤ 83 + 0
    omega
  · simpa [m_g203_i2, edgeWitness_g203_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 203, edge 3 -> 1. -/
def edgeWitness_g203_f3_t1 : Witness :=
  ⟨"1RB0RE_1RC1RF_1LD1RA_1LB1LD_1RA1LB_---0LE",
   "1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE",
   [14,3,16,17,13,20,24,13,0,9,20,24],
   [0,1,3,5,2,4],[3,5,1,0,2,4],true,false,70,83⟩
theorem edgeValid_g203_f3_t1 : Valid edgeWitness_g203_f3_t1 := by decide

theorem edge_g203_f3_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g203_i1) :
    WeightedBound B m_g203_i3 := by
  have hv : Valid edgeWitness_g203_f3_t1 := edgeValid_g203_f3_t1
  apply valid_weighted_bound edgeWitness_g203_f3_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g203_i3) 0 := by
      simpa [m_g203_i3, edgeWitness_g203_f3_t1, Witness.reverse] using hd
    rw [delaySet_g203_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g203_i1) 0 := by
      rw [delaySet_g203_i1]
      simp
    simpa [m_g203_i1, edgeWitness_g203_f3_t1, Witness.reverse] using hmem
  · change 70 + 0 ≤ 83 + 0
    omega
  · simpa [m_g203_i1, edgeWitness_g203_f3_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 204, edge 4 -> 0. -/
def edgeWitness_g204_f4_t0 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RA---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---",
   [2,9,9,4,23,1,15,18,14,7,5,0],
   [4,1,2,0,3,5],[2,4,1,3,0,5],true,false,5,0⟩
theorem edgeValid_g204_f4_t0 : Valid edgeWitness_g204_f4_t0 := by decide

theorem edge_g204_f4_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g204_i4) :
    WeightedBound B m_g204_i0 := by
  have hv : Valid edgeWitness_g204_f4_t0.reverse := reverse_valid edgeWitness_g204_f4_t0 (edgeValid_g204_f4_t0)
  apply valid_weighted_bound edgeWitness_g204_f4_t0.reverse hv B 2 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g204_i0) 0 := by
      simpa [m_g204_i0, edgeWitness_g204_f4_t0, Witness.reverse] using hd
    rw [delaySet_g204_i0] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g204_i4) 0 := by
      rw [delaySet_g204_i4]
      simp
    simpa [m_g204_i4, edgeWitness_g204_f4_t0, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 1
    omega
  · simpa [m_g204_i4, edgeWitness_g204_f4_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 204, edge 5 -> 2. -/
def edgeWitness_g204_f5_t2 : Witness :=
  ⟨"1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RF_0RA---",
   "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC1RF_0LB---",
   [2,9,16,11,20,24,19,5,7,18,10,0],
   [3,0,1,4,2,5],[1,3,0,2,4,5],false,true,5,0⟩
theorem edgeValid_g204_f5_t2 : Valid edgeWitness_g204_f5_t2 := by decide

theorem edge_g204_f5_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g204_i5) :
    WeightedBound B m_g204_i2 := by
  have hv : Valid edgeWitness_g204_f5_t2.reverse := reverse_valid edgeWitness_g204_f5_t2 (edgeValid_g204_f5_t2)
  apply valid_weighted_bound edgeWitness_g204_f5_t2.reverse hv B 2 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g204_i2) 0 := by
      simpa [m_g204_i2, edgeWitness_g204_f5_t2, Witness.reverse] using hd
    rw [delaySet_g204_i2] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g204_i5) 0 := by
      rw [delaySet_g204_i5]
      simp
    simpa [m_g204_i5, edgeWitness_g204_f5_t2, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 1
    omega
  · simpa [m_g204_i5, edgeWitness_g204_f5_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 204, edge 6 -> 3. -/
def edgeWitness_g204_f6_t3 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LB---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RA---",
   [2,7,9,4,23,1,15,18,14,7,5,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g204_f6_t3 : Valid edgeWitness_g204_f6_t3 := by decide

theorem edge_g204_f6_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g204_i3) :
    WeightedBound B m_g204_i6 := by
  have hv : Valid edgeWitness_g204_f6_t3 := edgeValid_g204_f6_t3
  apply valid_weighted_bound edgeWitness_g204_f6_t3 hv B 2 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g204_i6) 0 := by
      simpa [m_g204_i6, edgeWitness_g204_f6_t3, Witness.reverse] using hd
    rw [delaySet_g204_i6] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g204_i3) 0 := by
      rw [delaySet_g204_i3]
      simp
    simpa [m_g204_i3, edgeWitness_g204_f6_t3, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 1
    omega
  · simpa [m_g204_i3, edgeWitness_g204_f6_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 205, edge 1 -> 0. -/
def edgeWitness_g205_f1_t0 : Witness :=
  ⟨"1RB0LF_1RC---_0RD1LC_1LE0RE_1LF1RA_1RA0LA",
   "1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF",
   [2,19,21,3,22,17,17,11,18,10,13,0],
   [4,5,0,1,2,3],[1,2,3,4,5,0],true,false,44,41⟩
theorem edgeValid_g205_f1_t0 : Valid edgeWitness_g205_f1_t0 := by decide

theorem edge_g205_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g205_i1) :
    WeightedBound B m_g205_i0 := by
  have hv : Valid edgeWitness_g205_f1_t0.reverse := reverse_valid edgeWitness_g205_f1_t0 (edgeValid_g205_f1_t0)
  apply valid_weighted_bound edgeWitness_g205_f1_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g205_i0) 0 := by
      simpa [m_g205_i0, edgeWitness_g205_f1_t0, Witness.reverse] using hd
    rw [delaySet_g205_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g205_i1) 0 := by
      rw [delaySet_g205_i1]
      simp
    simpa [m_g205_i1, edgeWitness_g205_f1_t0, Witness.reverse] using hmem
  · change 41 + 1 ≤ 44 + 0
    omega
  · simpa [m_g205_i1, edgeWitness_g205_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 205, edge 2 -> 0. -/
def edgeWitness_g205_f2_t0 : Witness :=
  ⟨"1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE",
   "1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF",
   [2,19,21,3,22,17,17,11,18,10,13,0],
   [5,0,1,2,3,4],[1,2,3,4,5,0],true,false,13,3⟩
theorem edgeValid_g205_f2_t0 : Valid edgeWitness_g205_f2_t0 := by decide

theorem edge_g205_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g205_i2) :
    WeightedBound B m_g205_i0 := by
  have hv : Valid edgeWitness_g205_f2_t0.reverse := reverse_valid edgeWitness_g205_f2_t0 (edgeValid_g205_f2_t0)
  apply valid_weighted_bound edgeWitness_g205_f2_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g205_i0) 0 := by
      simpa [m_g205_i0, edgeWitness_g205_f2_t0, Witness.reverse] using hd
    rw [delaySet_g205_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g205_i2) 0 := by
      rw [delaySet_g205_i2]
      simp
    simpa [m_g205_i2, edgeWitness_g205_f2_t0, Witness.reverse] using hmem
  · change 3 + 1 ≤ 13 + 0
    omega
  · simpa [m_g205_i2, edgeWitness_g205_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 205, edge 3 -> 1. -/
def edgeWitness_g205_f3_t1 : Witness :=
  ⟨"1RB1LC_1LC0RC_1LD0RB_1LE---_0LF1RE_1RA0LA",
   "1RB0LF_1RC---_0RD1LC_1LE0RE_1LF1RA_1RA0LA",
   [2,19,21,3,22,17,17,11,18,10,13,0],
   [2,3,4,5,0,1],[4,5,0,1,2,3],false,true,4,0⟩
theorem edgeValid_g205_f3_t1 : Valid edgeWitness_g205_f3_t1 := by decide

theorem edge_g205_f3_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g205_i3) :
    WeightedBound B m_g205_i1 := by
  have hv : Valid edgeWitness_g205_f3_t1.reverse := reverse_valid edgeWitness_g205_f3_t1 (edgeValid_g205_f3_t1)
  apply valid_weighted_bound edgeWitness_g205_f3_t1.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g205_i1) 0 := by
      simpa [m_g205_i1, edgeWitness_g205_f3_t1, Witness.reverse] using hd
    rw [delaySet_g205_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g205_i3) 0 := by
      rw [delaySet_g205_i3]
      simp
    simpa [m_g205_i3, edgeWitness_g205_f3_t1, Witness.reverse] using hmem
  · change 0 + 0 ≤ 4 + 0
    omega
  · simpa [m_g205_i3, edgeWitness_g205_f3_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 206, edge 1 -> 0. -/
def edgeWitness_g206_f1_t0 : Witness :=
  ⟨"1RB0LF_1RC0LB_1LD---_0RE1LE_1RF1LA_1RA0RD",
   "1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA",
   [2,20,15,22,16,1,17,9,18,11,19,0],
   [3,4,5,0,1,2],[1,2,3,4,5,0],true,true,4,10⟩
theorem edgeValid_g206_f1_t0 : Valid edgeWitness_g206_f1_t0 := by decide

theorem edge_g206_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g206_i0) :
    WeightedBound B m_g206_i1 := by
  have hv : Valid edgeWitness_g206_f1_t0 := edgeValid_g206_f1_t0
  apply valid_weighted_bound edgeWitness_g206_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g206_i1) 0 := by
      simpa [m_g206_i1, edgeWitness_g206_f1_t0, Witness.reverse] using hd
    rw [delaySet_g206_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g206_i0) 0 := by
      rw [delaySet_g206_i0]
      simp
    simpa [m_g206_i0, edgeWitness_g206_f1_t0, Witness.reverse] using hmem
  · change 4 + 0 ≤ 10 + 1
    omega
  · simpa [m_g206_i0, edgeWitness_g206_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 211, edge 1 -> 0. -/
def edgeWitness_g211_f1_t0 : Witness :=
  ⟨"1RB---_1RC0LF_1RD1RB_1RE0RA_1RF0RB_1LB1LE",
   "1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---",
   [14,3,16,5,17,0,23,20,18,10,13,17],
   [2,4,5,0,1,3],[3,4,5,0,1,2],true,false,14,14⟩
theorem edgeValid_g211_f1_t0 : Valid edgeWitness_g211_f1_t0 := by decide

theorem edge_g211_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g211_i0) :
    WeightedBound B m_g211_i1 := by
  have hv : Valid edgeWitness_g211_f1_t0 := edgeValid_g211_f1_t0
  apply valid_weighted_bound edgeWitness_g211_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g211_i1) 0 := by
      simpa [m_g211_i1, edgeWitness_g211_f1_t0, Witness.reverse] using hd
    rw [delaySet_g211_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g211_i0) 0 := by
      rw [delaySet_g211_i0]
      simp
    simpa [m_g211_i0, edgeWitness_g211_f1_t0, Witness.reverse] using hmem
  · change 14 + 0 ≤ 14 + 0
    omega
  · simpa [m_g211_i0, edgeWitness_g211_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 217, edge 1 -> 0. -/
def edgeWitness_g217_f1_t0 : Witness :=
  ⟨"1RB0LB_1LC0RE_---1LD_1LE0LA_1RB1RF_0LB0LC",
   "1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB",
   [2,3,15,10,0,17,20,19,16,6,20,2],
   [5,1,2,4,3,0],[3,1,2,4,0,5],false,false,1,1⟩
theorem edgeValid_g217_f1_t0 : Valid edgeWitness_g217_f1_t0 := by decide

theorem edge_g217_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g217_i0) :
    WeightedBound B m_g217_i1 := by
  have hv : Valid edgeWitness_g217_f1_t0 := edgeValid_g217_f1_t0
  apply valid_weighted_bound edgeWitness_g217_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g217_i1) 0 := by
      simpa [m_g217_i1, edgeWitness_g217_f1_t0, Witness.reverse] using hd
    rw [delaySet_g217_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g217_i0) 0 := by
      rw [delaySet_g217_i0]
      simp
    simpa [m_g217_i0, edgeWitness_g217_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g217_i0, edgeWitness_g217_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 218, edge 1 -> 0. -/
def edgeWitness_g218_f1_t0 : Witness :=
  ⟨"1RB0RA_1LC0LB_1RE0LD_1LE0LF_1LA0RC_1LA---",
   "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---",
   [14,1,21,4,17,8,15,6,19,11,17,0],
   [4,0,1,3,2,5],[1,2,4,0,3,5],false,false,0,4⟩
theorem edgeValid_g218_f1_t0 : Valid edgeWitness_g218_f1_t0 := by decide

theorem edge_g218_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g218_i0) :
    WeightedBound B m_g218_i1 := by
  have hv : Valid edgeWitness_g218_f1_t0 := edgeValid_g218_f1_t0
  apply valid_weighted_bound edgeWitness_g218_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g218_i1) 0 := by
      simpa [m_g218_i1, edgeWitness_g218_f1_t0, Witness.reverse] using hd
    rw [delaySet_g218_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g218_i0) 0 := by
      rw [delaySet_g218_i0]
      simp
    simpa [m_g218_i0, edgeWitness_g218_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 4 + 0
    omega
  · simpa [m_g218_i0, edgeWitness_g218_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 226, edge 1 -> 0. -/
def edgeWitness_g226_f1_t0 : Witness :=
  ⟨"1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---",
   "1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD",
   [2,9,4,21,23,0,12,1,16,1,22,19],
   [4,3,5,0,1,2],[2,4,3,0,1,5],true,false,12,0⟩
theorem edgeValid_g226_f1_t0 : Valid edgeWitness_g226_f1_t0 := by decide

theorem edge_g226_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g226_i1) :
    WeightedBound B m_g226_i0 := by
  have hv : Valid edgeWitness_g226_f1_t0.reverse := reverse_valid edgeWitness_g226_f1_t0 (edgeValid_g226_f1_t0)
  apply valid_weighted_bound edgeWitness_g226_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g226_i0) 0 := by
      simpa [m_g226_i0, edgeWitness_g226_f1_t0, Witness.reverse] using hd
    rw [delaySet_g226_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g226_i1) 0 := by
      rw [delaySet_g226_i1]
      simp
    simpa [m_g226_i1, edgeWitness_g226_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 12 + 0
    omega
  · simpa [m_g226_i1, edgeWitness_g226_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 231, edge 1 -> 0. -/
def edgeWitness_g231_f1_t0 : Witness :=
  ⟨"1RB1RF_1LC0LE_1RD0LB_0RA1RC_0RC0LA_0RC---",
   "1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---",
   [2,9,16,11,17,18,3,14,20,7,2,0],
   [2,4,1,3,0,5],[4,1,3,2,0,5],true,false,11,25⟩
theorem edgeValid_g231_f1_t0 : Valid edgeWitness_g231_f1_t0 := by decide

theorem edge_g231_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g231_i0) :
    WeightedBound B m_g231_i1 := by
  have hv : Valid edgeWitness_g231_f1_t0 := edgeValid_g231_f1_t0
  apply valid_weighted_bound edgeWitness_g231_f1_t0 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g231_i1) 0 := by
      simpa [m_g231_i1, edgeWitness_g231_f1_t0, Witness.reverse] using hd
    rw [delaySet_g231_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g231_i0) 0 := by
      rw [delaySet_g231_i0]
      simp
    simpa [m_g231_i0, edgeWitness_g231_f1_t0, Witness.reverse] using hmem
  · change 11 + 1 ≤ 25 + 0
    omega
  · simpa [m_g231_i0, edgeWitness_g231_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 232, edge 1 -> 0. -/
def edgeWitness_g232_f1_t0 : Witness :=
  ⟨"1RB1RA_0RC0LD_1LD0RF_0LE0LC_1LB1LD_1RA---",
   "1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF",
   [2,3,16,13,13,11,9,1,24,0,22,24],
   [5,3,2,0,1,4],[2,0,1,3,4,5],false,true,8,13⟩
theorem edgeValid_g232_f1_t0 : Valid edgeWitness_g232_f1_t0 := by decide

theorem edge_g232_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g232_i0) :
    WeightedBound B m_g232_i1 := by
  have hv : Valid edgeWitness_g232_f1_t0 := edgeValid_g232_f1_t0
  apply valid_weighted_bound edgeWitness_g232_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g232_i1) 0 := by
      simpa [m_g232_i1, edgeWitness_g232_f1_t0, Witness.reverse] using hd
    rw [delaySet_g232_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g232_i0) 0 := by
      rw [delaySet_g232_i0]
      simp
    simpa [m_g232_i0, edgeWitness_g232_f1_t0, Witness.reverse] using hmem
  · change 8 + 0 ≤ 13 + 1
    omega
  · simpa [m_g232_i0, edgeWitness_g232_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 236, edge 3 -> 0. -/
def edgeWitness_g236_f3_t0 : Witness :=
  ⟨"1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0RD_---0RB",
   "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC",
   [2,9,22,15,17,13,23,22,14,6,0,10],
   [1,3,4,2,0,5],[4,1,3,2,0,5],false,true,4,8⟩
theorem edgeValid_g236_f3_t0 : Valid edgeWitness_g236_f3_t0 := by decide

theorem edge_g236_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g236_i0) :
    WeightedBound B m_g236_i3 := by
  have hv : Valid edgeWitness_g236_f3_t0 := edgeValid_g236_f3_t0
  apply valid_weighted_bound edgeWitness_g236_f3_t0 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g236_i3) 0 := by
      simpa [m_g236_i3, edgeWitness_g236_f3_t0, Witness.reverse] using hd
    rw [delaySet_g236_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g236_i0) 0 := by
      rw [delaySet_g236_i0]
      simp
    simpa [m_g236_i0, edgeWitness_g236_f3_t0, Witness.reverse] using hmem
  · change 4 + 1 ≤ 8 + 0
    omega
  · simpa [m_g236_i0, edgeWitness_g236_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 236, edge 4 -> 1. -/
def edgeWitness_g236_f4_t1 : Witness :=
  ⟨"1RB0RF_1LC1RD_1LA1LC_1RA1RE_1LD0RB_---0LC",
   "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB",
   [14,3,22,17,0,10,19,22,13,18,23,2],
   [0,1,3,4,5,2],[1,3,0,4,5,2],true,false,6,6⟩
theorem edgeValid_g236_f4_t1 : Valid edgeWitness_g236_f4_t1 := by decide

theorem edge_g236_f4_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g236_i1) :
    WeightedBound B m_g236_i4 := by
  have hv : Valid edgeWitness_g236_f4_t1 := edgeValid_g236_f4_t1
  apply valid_weighted_bound edgeWitness_g236_f4_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g236_i4) 0 := by
      simpa [m_g236_i4, edgeWitness_g236_f4_t1, Witness.reverse] using hd
    rw [delaySet_g236_i4] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g236_i1) 0 := by
      rw [delaySet_g236_i1]
      simp
    simpa [m_g236_i1, edgeWitness_g236_f4_t1, Witness.reverse] using hmem
  · change 6 + 0 ≤ 6 + 0
    omega
  · simpa [m_g236_i1, edgeWitness_g236_f4_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 236, edge 5 -> 2. -/
def edgeWitness_g236_f5_t2 : Witness :=
  ⟨"1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC",
   "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0LA_---0RB",
   [2,2,21,16,23,21,17,13,14,6,0,9],
   [4,1,2,3,0,5],[1,2,4,3,0,5],true,false,8,6⟩
theorem edgeValid_g236_f5_t2 : Valid edgeWitness_g236_f5_t2 := by decide

theorem edge_g236_f5_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g236_i5) :
    WeightedBound B m_g236_i2 := by
  have hv : Valid edgeWitness_g236_f5_t2.reverse := reverse_valid edgeWitness_g236_f5_t2 (edgeValid_g236_f5_t2)
  apply valid_weighted_bound edgeWitness_g236_f5_t2.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g236_i2) 0 := by
      simpa [m_g236_i2, edgeWitness_g236_f5_t2, Witness.reverse] using hd
    rw [delaySet_g236_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g236_i5) 0 := by
      rw [delaySet_g236_i5]
      simp
    simpa [m_g236_i5, edgeWitness_g236_f5_t2, Witness.reverse] using hmem
  · change 6 + 1 ≤ 8 + 0
    omega
  · simpa [m_g236_i5, edgeWitness_g236_f5_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 237, edge 1 -> 0. -/
def edgeWitness_g237_f1_t0 : Witness :=
  ⟨"1RB1RE_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---",
   "1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---",
   [2,15,10,17,18,16,24,1,4,0,13,12],
   [2,5,0,1,3,4],[3,5,0,2,1,4],true,false,1,30⟩
theorem edgeValid_g237_f1_t0 : Valid edgeWitness_g237_f1_t0 := by decide

theorem edge_g237_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g237_i0) :
    WeightedBound B m_g237_i1 := by
  have hv : Valid edgeWitness_g237_f1_t0 := edgeValid_g237_f1_t0
  apply valid_weighted_bound edgeWitness_g237_f1_t0 hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g237_i1) 0 := by
      simpa [m_g237_i1, edgeWitness_g237_f1_t0, Witness.reverse] using hd
    rw [delaySet_g237_i1] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g237_i0) 0 := by
      rw [delaySet_g237_i0]
      simp
    simpa [m_g237_i0, edgeWitness_g237_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 30 + 2
    omega
  · simpa [m_g237_i0, edgeWitness_g237_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 238, edge 3 -> 0. -/
def edgeWitness_g238_f3_t0 : Witness :=
  ⟨"1RB1RC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD",
   "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC",
   [2,9,0,22,23,19,21,6,16,15,16,1],
   [4,3,2,0,1,5],[5,3,2,0,1,4],true,true,1,1⟩
theorem edgeValid_g238_f3_t0 : Valid edgeWitness_g238_f3_t0 := by decide

theorem edge_g238_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g238_i0) :
    WeightedBound B m_g238_i3 := by
  have hv : Valid edgeWitness_g238_f3_t0 := edgeValid_g238_f3_t0
  apply valid_weighted_bound edgeWitness_g238_f3_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g238_i3) 0 := by
      simpa [m_g238_i3, edgeWitness_g238_f3_t0, Witness.reverse] using hd
    rw [delaySet_g238_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g238_i0) 0 := by
      rw [delaySet_g238_i0]
      simp
    simpa [m_g238_i0, edgeWitness_g238_f3_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g238_i0, edgeWitness_g238_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 238, edge 2 -> 1. -/
def edgeWitness_g238_f2_t1 : Witness :=
  ⟨"1RB0LC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD",
   "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC",
   [2,9,0,22,23,19,21,6,16,9,16,1],
   [4,3,2,0,1,5],[5,3,2,0,1,4],true,true,1,1⟩
theorem edgeValid_g238_f2_t1 : Valid edgeWitness_g238_f2_t1 := by decide

theorem edge_g238_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g238_i1) :
    WeightedBound B m_g238_i2 := by
  have hv : Valid edgeWitness_g238_f2_t1 := edgeValid_g238_f2_t1
  apply valid_weighted_bound edgeWitness_g238_f2_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g238_i2) 0 := by
      simpa [m_g238_i2, edgeWitness_g238_f2_t1, Witness.reverse] using hd
    rw [delaySet_g238_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g238_i1) 0 := by
      rw [delaySet_g238_i1]
      simp
    simpa [m_g238_i1, edgeWitness_g238_f2_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g238_i1, edgeWitness_g238_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 246, edge 1 -> 0. -/
def edgeWitness_g246_f1_t0 : Witness :=
  ⟨"1RB0LE_1RC1RB_1RD0RA_1RE1LC_0LA0RF_1LE---",
   "1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---",
   [2,9,22,1,13,0,23,22,24,8,19,17],
   [1,3,4,5,0,2],[5,0,1,3,4,2],false,false,0,4⟩
theorem edgeValid_g246_f1_t0 : Valid edgeWitness_g246_f1_t0 := by decide

theorem edge_g246_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g246_i0) :
    WeightedBound B m_g246_i1 := by
  have hv : Valid edgeWitness_g246_f1_t0 := edgeValid_g246_f1_t0
  apply valid_weighted_bound edgeWitness_g246_f1_t0 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g246_i1) 0 := by
      simpa [m_g246_i1, edgeWitness_g246_f1_t0, Witness.reverse] using hd
    rw [delaySet_g246_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g246_i0) 0 := by
      rw [delaySet_g246_i0]
      simp
    simpa [m_g246_i0, edgeWitness_g246_f1_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 4 + 0
    omega
  · simpa [m_g246_i0, edgeWitness_g246_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 252, edge 1 -> 0. -/
def edgeWitness_g252_f1_t0 : Witness :=
  ⟨"1RB---_0RC1RA_1RD0RE_1LE0RF_0LF0LE_1RB0LC",
   "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---",
   [2,1,21,4,10,23,24,7,21,0,13,8],
   [4,2,3,5,0,1],[1,2,3,5,0,4],false,false,1,1⟩
theorem edgeValid_g252_f1_t0 : Valid edgeWitness_g252_f1_t0 := by decide

theorem edge_g252_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g252_i0) :
    WeightedBound B m_g252_i1 := by
  have hv : Valid edgeWitness_g252_f1_t0 := edgeValid_g252_f1_t0
  apply valid_weighted_bound edgeWitness_g252_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g252_i1) 0 := by
      simpa [m_g252_i1, edgeWitness_g252_f1_t0, Witness.reverse] using hd
    rw [delaySet_g252_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g252_i0) 0 := by
      rw [delaySet_g252_i0]
      simp
    simpa [m_g252_i0, edgeWitness_g252_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [m_g252_i0, edgeWitness_g252_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 255, edge 1 -> 0. -/
def edgeWitness_g255_f1_t0 : Witness :=
  ⟨"1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1RB---",
   "1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD",
   [2,1,21,22,20,17,13,10,18,3,13,0],
   [3,0,1,2,4,5],[5,0,1,2,3,4],true,true,1,1⟩
theorem edgeValid_g255_f1_t0 : Valid edgeWitness_g255_f1_t0 := by decide

theorem edge_g255_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g255_i0) :
    WeightedBound B m_g255_i1 := by
  have hv : Valid edgeWitness_g255_f1_t0 := edgeValid_g255_f1_t0
  apply valid_weighted_bound edgeWitness_g255_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g255_i1) 0 := by
      simpa [m_g255_i1, edgeWitness_g255_f1_t0, Witness.reverse] using hd
    rw [delaySet_g255_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g255_i0) 0 := by
      rw [delaySet_g255_i0]
      simp
    simpa [m_g255_i0, edgeWitness_g255_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g255_i0, edgeWitness_g255_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 259, edge 1 -> 0. -/
def edgeWitness_g259_f1_t0 : Witness :=
  ⟨"1RB1RE_1LC1RF_1LA0LD_1LE1LE_0RA0LC_1RA---",
   "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD",
   [2,9,16,13,20,11,21,18,19,19,14,0],
   [1,3,2,4,0,5],[5,1,3,2,4,0],true,true,4,5⟩
theorem edgeValid_g259_f1_t0 : Valid edgeWitness_g259_f1_t0 := by decide

theorem edge_g259_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g259_i0) :
    WeightedBound B m_g259_i1 := by
  have hv : Valid edgeWitness_g259_f1_t0 := edgeValid_g259_f1_t0
  apply valid_weighted_bound edgeWitness_g259_f1_t0 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g259_i1) 0 := by
      simpa [m_g259_i1, edgeWitness_g259_f1_t0, Witness.reverse] using hd
    rw [delaySet_g259_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g259_i0) 0 := by
      rw [delaySet_g259_i0]
      simp
    simpa [m_g259_i0, edgeWitness_g259_f1_t0, Witness.reverse] using hmem
  · change 4 + 1 ≤ 5 + 0
    omega
  · simpa [m_g259_i0, edgeWitness_g259_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 260, edge 1 -> 0. -/
def edgeWitness_g260_f1_t0 : Witness :=
  ⟨"1RB0LC_1LC1RF_1LE0LD_1LC0RE_1RD0RA_0RD---",
   "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---",
   [2,0,21,4,22,8,14,5,18,9,21,13],
   [4,5,2,1,3,0],[3,1,2,4,5,0],true,true,2,2⟩
theorem edgeValid_g260_f1_t0 : Valid edgeWitness_g260_f1_t0 := by decide

theorem edge_g260_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g260_i0) :
    WeightedBound B m_g260_i1 := by
  have hv : Valid edgeWitness_g260_f1_t0 := edgeValid_g260_f1_t0
  apply valid_weighted_bound edgeWitness_g260_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g260_i1) 0 := by
      simpa [m_g260_i1, edgeWitness_g260_f1_t0, Witness.reverse] using hd
    rw [delaySet_g260_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g260_i0) 0 := by
      rw [delaySet_g260_i0]
      simp
    simpa [m_g260_i0, edgeWitness_g260_f1_t0, Witness.reverse] using hmem
  · change 2 + 0 ≤ 2 + 0
    omega
  · simpa [m_g260_i0, edgeWitness_g260_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 3 -> 0. -/
def edgeWitness_g265_f3_t0 : Witness :=
  ⟨"1RB---_0RC1RE_1RD1RA_1LE0LF_0RD0LD_0RA0LD",
   "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD",
   [2,8,19,9,4,8,17,0,6,13,14,16],
   [3,4,5,1,0,2],[1,0,2,3,4,5],true,false,0,4⟩
theorem edgeValid_g265_f3_t0 : Valid edgeWitness_g265_f3_t0 := by decide

theorem edge_g265_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i0) :
    WeightedBound B m_g265_i3 := by
  have hv : Valid edgeWitness_g265_f3_t0 := edgeValid_g265_f3_t0
  apply valid_weighted_bound edgeWitness_g265_f3_t0 hv B 1 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i3) 0 := by
      simpa [m_g265_i3, edgeWitness_g265_f3_t0, Witness.reverse] using hd
    rw [delaySet_g265_i3] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g265_i0) 0 := by
      rw [delaySet_g265_i0]
      simp
    simpa [m_g265_i0, edgeWitness_g265_f3_t0, Witness.reverse] using hmem
  · change 0 + 1 ≤ 4 + 1
    omega
  · simpa [m_g265_i0, edgeWitness_g265_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 9 -> 1. -/
def edgeWitness_g265_f9_t1 : Witness :=
  ⟨"1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB1RB",
   "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---",
   [2,9,16,16,19,7,5,13,15,18,16,0],
   [5,3,4,2,0,1],[2,0,1,3,4,5],true,false,1,3⟩
theorem edgeValid_g265_f9_t1 : Valid edgeWitness_g265_f9_t1 := by decide

theorem edge_g265_f9_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i1) :
    WeightedBound B m_g265_i9 := by
  have hv : Valid edgeWitness_g265_f9_t1 := edgeValid_g265_f9_t1
  apply valid_weighted_bound edgeWitness_g265_f9_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i9) 0 := by
      simpa [m_g265_i9, edgeWitness_g265_f9_t1, Witness.reverse] using hd
    rw [delaySet_g265_i9] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g265_i1) 0 := by
      rw [delaySet_g265_i1]
      simp
    simpa [m_g265_i1, edgeWitness_g265_f9_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 3 + 0
    omega
  · simpa [m_g265_i1, edgeWitness_g265_f9_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 11 -> 1. -/
def edgeWitness_g265_f11_t1 : Witness :=
  ⟨"1RB1RB_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---",
   "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---",
   [2,9,16,16,19,7,5,13,15,18,16,0],
   [1,3,4,2,0,5],[2,0,1,3,4,5],true,false,1,3⟩
theorem edgeValid_g265_f11_t1 : Valid edgeWitness_g265_f11_t1 := by decide

theorem edge_g265_f11_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i1) :
    WeightedBound B m_g265_i11 := by
  have hv : Valid edgeWitness_g265_f11_t1 := edgeValid_g265_f11_t1
  apply valid_weighted_bound edgeWitness_g265_f11_t1 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i11) 0 := by
      simpa [m_g265_i11, edgeWitness_g265_f11_t1, Witness.reverse] using hd
    rw [delaySet_g265_i11] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g265_i1) 0 := by
      rw [delaySet_g265_i1]
      simp
    simpa [m_g265_i1, edgeWitness_g265_f11_t1, Witness.reverse] using hmem
  · change 1 + 1 ≤ 3 + 0
    omega
  · simpa [m_g265_i1, edgeWitness_g265_f11_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 12 -> 2. -/
def edgeWitness_g265_f12_t2 : Witness :=
  ⟨"1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB0LE",
   "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---",
   [2,9,16,7,19,7,5,13,15,18,16,0],
   [5,3,4,2,0,1],[2,0,1,3,4,5],true,false,1,5⟩
theorem edgeValid_g265_f12_t2 : Valid edgeWitness_g265_f12_t2 := by decide

theorem edge_g265_f12_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i2) :
    WeightedBound B m_g265_i12 := by
  have hv : Valid edgeWitness_g265_f12_t2 := edgeValid_g265_f12_t2
  apply valid_weighted_bound edgeWitness_g265_f12_t2 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i12) 0 := by
      simpa [m_g265_i12, edgeWitness_g265_f12_t2, Witness.reverse] using hd
    rw [delaySet_g265_i12] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g265_i2) 0 := by
      rw [delaySet_g265_i2]
      simp
    simpa [m_g265_i2, edgeWitness_g265_f12_t2, Witness.reverse] using hmem
  · change 1 + 0 ≤ 5 + 0
    omega
  · simpa [m_g265_i2, edgeWitness_g265_f12_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 13 -> 2. -/
def edgeWitness_g265_f13_t2 : Witness :=
  ⟨"1RB0LE_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---",
   "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---",
   [2,9,16,7,19,7,5,13,15,18,16,0],
   [1,3,4,2,0,5],[2,0,1,3,4,5],true,false,0,4⟩
theorem edgeValid_g265_f13_t2 : Valid edgeWitness_g265_f13_t2 := by decide

theorem edge_g265_f13_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i2) :
    WeightedBound B m_g265_i13 := by
  have hv : Valid edgeWitness_g265_f13_t2 := edgeValid_g265_f13_t2
  apply valid_weighted_bound edgeWitness_g265_f13_t2 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i13) 0 := by
      simpa [m_g265_i13, edgeWitness_g265_f13_t2, Witness.reverse] using hd
    rw [delaySet_g265_i13] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g265_i2) 0 := by
      rw [delaySet_g265_i2]
      simp
    simpa [m_g265_i2, edgeWitness_g265_f13_t2, Witness.reverse] using hmem
  · change 0 + 1 ≤ 4 + 0
    omega
  · simpa [m_g265_i2, edgeWitness_g265_f13_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 6 -> 4. -/
def edgeWitness_g265_f6_t4 : Witness :=
  ⟨"1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC",
   "1RB1LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RD---",
   [2,9,16,23,19,7,6,13,3,0,15,14],
   [2,0,1,4,3,5],[1,3,5,2,0,4],false,true,6,0⟩
theorem edgeValid_g265_f6_t4 : Valid edgeWitness_g265_f6_t4 := by decide

theorem edge_g265_f6_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i6) :
    WeightedBound B m_g265_i4 := by
  have hv : Valid edgeWitness_g265_f6_t4.reverse := reverse_valid edgeWitness_g265_f6_t4 (edgeValid_g265_f6_t4)
  apply valid_weighted_bound edgeWitness_g265_f6_t4.reverse hv B 1 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i4) 0 := by
      simpa [m_g265_i4, edgeWitness_g265_f6_t4, Witness.reverse] using hd
    rw [delaySet_g265_i4] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g265_i6) 0 := by
      rw [delaySet_g265_i6]
      simp
    simpa [m_g265_i6, edgeWitness_g265_f6_t4, Witness.reverse] using hmem
  · change 0 + 1 ≤ 6 + 1
    omega
  · simpa [m_g265_i6, edgeWitness_g265_f6_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 7 -> 5. -/
def edgeWitness_g265_f7_t5 : Witness :=
  ⟨"1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---",
   "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1LE1RB",
   [2,9,19,16,19,7,5,13,15,18,16,0],
   [1,0,3,4,2,5],[5,3,4,2,0,1],false,true,3,1⟩
theorem edgeValid_g265_f7_t5 : Valid edgeWitness_g265_f7_t5 := by decide

theorem edge_g265_f7_t5_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i7) :
    WeightedBound B m_g265_i5 := by
  have hv : Valid edgeWitness_g265_f7_t5.reverse := reverse_valid edgeWitness_g265_f7_t5 (edgeValid_g265_f7_t5)
  apply valid_weighted_bound edgeWitness_g265_f7_t5.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i5) 0 := by
      simpa [m_g265_i5, edgeWitness_g265_f7_t5, Witness.reverse] using hd
    rw [delaySet_g265_i5] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g265_i7) 0 := by
      rw [delaySet_g265_i7]
      simp
    simpa [m_g265_i7, edgeWitness_g265_f7_t5, Witness.reverse] using hmem
  · change 1 + 0 ≤ 3 + 1
    omega
  · simpa [m_g265_i7, edgeWitness_g265_f7_t5, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 14 -> 7. -/
def edgeWitness_g265_f14_t7 : Witness :=
  ⟨"1RB0RB_0LC0RA_1RB1LD_0LE1LB_1LA1LF_1LD---",
   "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---",
   [2,9,19,16,19,7,5,13,15,18,16,0],
   [2,0,1,3,4,5],[1,0,3,4,2,5],false,false,1,1⟩
theorem edgeValid_g265_f14_t7 : Valid edgeWitness_g265_f14_t7 := by decide

theorem edge_g265_f14_t7_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i7) :
    WeightedBound B m_g265_i14 := by
  have hv : Valid edgeWitness_g265_f14_t7 := edgeValid_g265_f14_t7
  apply valid_weighted_bound edgeWitness_g265_f14_t7 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i14) 0 := by
      simpa [m_g265_i14, edgeWitness_g265_f14_t7, Witness.reverse] using hd
    rw [delaySet_g265_i14] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g265_i7) 0 := by
      rw [delaySet_g265_i7]
      simp
    simpa [m_g265_i7, edgeWitness_g265_f14_t7, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [m_g265_i7, edgeWitness_g265_f14_t7, Witness.reverse] using h

/-- Weighted root-merge transfer for group 265, edge 10 -> 8. -/
def edgeWitness_g265_f10_t8 : Witness :=
  ⟨"1RB0LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RA---",
   "1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC",
   [2,9,16,11,19,7,6,13,2,0,15,14],
   [1,3,5,2,0,4],[2,0,1,4,3,5],true,false,0,4⟩
theorem edgeValid_g265_f10_t8 : Valid edgeWitness_g265_f10_t8 := by decide

theorem edge_g265_f10_t8_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g265_i8) :
    WeightedBound B m_g265_i10 := by
  have hv : Valid edgeWitness_g265_f10_t8 := edgeValid_g265_f10_t8
  apply valid_weighted_bound edgeWitness_g265_f10_t8 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g265_i10) 0 := by
      simpa [m_g265_i10, edgeWitness_g265_f10_t8, Witness.reverse] using hd
    rw [delaySet_g265_i10] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g265_i8) 0 := by
      rw [delaySet_g265_i8]
      simp
    simpa [m_g265_i8, edgeWitness_g265_f10_t8, Witness.reverse] using hmem
  · change 0 + 1 ≤ 4 + 0
    omega
  · simpa [m_g265_i8, edgeWitness_g265_f10_t8, Witness.reverse] using h

/-- Weighted root-merge transfer for group 271, edge 1 -> 0. -/
def edgeWitness_g271_f1_t0 : Witness :=
  ⟨"1RB0RF_1LC0RA_0LE1LD_1LC---_1LA1LF_0LB0RE",
   "1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA",
   [2,9,16,11,17,13,3,18,20,7,16,0],
   [4,1,3,5,2,0],[2,4,1,3,5,0],false,true,25,11⟩
theorem edgeValid_g271_f1_t0 : Valid edgeWitness_g271_f1_t0 := by decide

theorem edge_g271_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g271_i1) :
    WeightedBound B m_g271_i0 := by
  have hv : Valid edgeWitness_g271_f1_t0.reverse := reverse_valid edgeWitness_g271_f1_t0 (edgeValid_g271_f1_t0)
  apply valid_weighted_bound edgeWitness_g271_f1_t0.reverse hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g271_i0) 0 := by
      simpa [m_g271_i0, edgeWitness_g271_f1_t0, Witness.reverse] using hd
    rw [delaySet_g271_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g271_i1) 0 := by
      rw [delaySet_g271_i1]
      simp
    simpa [m_g271_i1, edgeWitness_g271_f1_t0, Witness.reverse] using hmem
  · change 11 + 1 ≤ 25 + 0
    omega
  · simpa [m_g271_i1, edgeWitness_g271_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 276, edge 1 -> 0. -/
def edgeWitness_g276_f1_t0 : Witness :=
  ⟨"1RB1RE_1RC0RF_1RD0RE_1LE1LC_1RA0LD_1RE---",
   "1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---",
   [14,3,16,5,17,0,23,20,18,10,13,17],
   [5,0,1,3,4,2],[0,1,3,4,5,2],true,true,5,6⟩
theorem edgeValid_g276_f1_t0 : Valid edgeWitness_g276_f1_t0 := by decide

theorem edge_g276_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g276_i0) :
    WeightedBound B m_g276_i1 := by
  have hv : Valid edgeWitness_g276_f1_t0 := edgeValid_g276_f1_t0
  apply valid_weighted_bound edgeWitness_g276_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g276_i1) 0 := by
      simpa [m_g276_i1, edgeWitness_g276_f1_t0, Witness.reverse] using hd
    rw [delaySet_g276_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g276_i0) 0 := by
      rw [delaySet_g276_i0]
      simp
    simpa [m_g276_i0, edgeWitness_g276_f1_t0, Witness.reverse] using hmem
  · change 5 + 0 ≤ 6 + 0
    omega
  · simpa [m_g276_i0, edgeWitness_g276_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 289, edge 1 -> 0. -/
def edgeWitness_g289_f1_t0 : Witness :=
  ⟨"1RB1RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_0RC---",
   "1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---",
   [2,0,21,4,22,8,14,5,18,9,16,13],
   [5,3,1,2,4,0],[2,3,1,4,5,0],true,false,5,1⟩
theorem edgeValid_g289_f1_t0 : Valid edgeWitness_g289_f1_t0 := by decide

theorem edge_g289_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g289_i1) :
    WeightedBound B m_g289_i0 := by
  have hv : Valid edgeWitness_g289_f1_t0.reverse := reverse_valid edgeWitness_g289_f1_t0 (edgeValid_g289_f1_t0)
  apply valid_weighted_bound edgeWitness_g289_f1_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g289_i0) 0 := by
      simpa [m_g289_i0, edgeWitness_g289_f1_t0, Witness.reverse] using hd
    rw [delaySet_g289_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g289_i1) 0 := by
      rw [delaySet_g289_i1]
      simp
    simpa [m_g289_i1, edgeWitness_g289_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 5 + 0
    omega
  · simpa [m_g289_i1, edgeWitness_g289_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 297, edge 4 -> 3. -/
def edgeWitness_g297_f4_t3 : Witness :=
  ⟨"1RB---_0RC1RC_1LD0RD_0LE0LF_1RA0LB_1RB1LE",
   "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---",
   [2,3,22,5,23,14,23,0,12,24,13,7],
   [3,4,5,0,1,2],[2,4,5,0,1,3],false,false,1,1⟩
theorem edgeValid_g297_f4_t3 : Valid edgeWitness_g297_f4_t3 := by decide

theorem edge_g297_f4_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g297_i3) :
    WeightedBound B m_g297_i4 := by
  have hv : Valid edgeWitness_g297_f4_t3 := edgeValid_g297_f4_t3
  apply valid_weighted_bound edgeWitness_g297_f4_t3 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g297_i4) 0 := by
      simpa [m_g297_i4, edgeWitness_g297_f4_t3, Witness.reverse] using hd
    rw [delaySet_g297_i4] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g297_i3) 0 := by
      rw [delaySet_g297_i3]
      simp
    simpa [m_g297_i3, edgeWitness_g297_f4_t3, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g297_i3, edgeWitness_g297_f4_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 297, edge 7 -> 6. -/
def edgeWitness_g297_f7_t6 : Witness :=
  ⟨"1RB---_0RC1RC_1LD0RD_0LE0LF_1RA1LD_1RB1LE",
   "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---",
   [2,3,22,13,23,14,23,0,12,24,13,7],
   [3,4,5,0,1,2],[2,4,5,0,1,3],false,false,1,1⟩
theorem edgeValid_g297_f7_t6 : Valid edgeWitness_g297_f7_t6 := by decide

theorem edge_g297_f7_t6_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g297_i6) :
    WeightedBound B m_g297_i7 := by
  have hv : Valid edgeWitness_g297_f7_t6 := edgeValid_g297_f7_t6
  apply valid_weighted_bound edgeWitness_g297_f7_t6 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g297_i7) 0 := by
      simpa [m_g297_i7, edgeWitness_g297_f7_t6, Witness.reverse] using hd
    rw [delaySet_g297_i7] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g297_i6) 0 := by
      rw [delaySet_g297_i6]
      simp
    simpa [m_g297_i6, edgeWitness_g297_f7_t6, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g297_i6, edgeWitness_g297_f7_t6, Witness.reverse] using h

/-- Weighted root-merge transfer for group 303, edge 1 -> 0. -/
def edgeWitness_g303_f1_t0 : Witness :=
  ⟨"1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_0RB1RA",
   "1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC",
   [2,9,19,10,23,6,24,0,7,20,15,5],
   [1,0,3,5,2,4],[3,5,2,4,1,0],false,false,3,0⟩
theorem edgeValid_g303_f1_t0 : Valid edgeWitness_g303_f1_t0 := by decide

theorem edge_g303_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g303_i1) :
    WeightedBound B m_g303_i0 := by
  have hv : Valid edgeWitness_g303_f1_t0.reverse := reverse_valid edgeWitness_g303_f1_t0 (edgeValid_g303_f1_t0)
  apply valid_weighted_bound edgeWitness_g303_f1_t0.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g303_i0) 0 := by
      simpa [m_g303_i0, edgeWitness_g303_f1_t0, Witness.reverse] using hd
    rw [delaySet_g303_i0] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g303_i1) 0 := by
      rw [delaySet_g303_i1]
      simp
    simpa [m_g303_i1, edgeWitness_g303_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 2
    omega
  · simpa [m_g303_i1, edgeWitness_g303_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 315, edge 3 -> 0. -/
def edgeWitness_g315_f3_t0 : Witness :=
  ⟨"1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RA",
   "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---",
   [2,3,16,17,13,12,21,10,13,0,22,5],
   [4,0,1,3,2,5],[2,0,1,3,5,4],true,true,1,1⟩
theorem edgeValid_g315_f3_t0 : Valid edgeWitness_g315_f3_t0 := by decide

theorem edge_g315_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g315_i0) :
    WeightedBound B m_g315_i3 := by
  have hv : Valid edgeWitness_g315_f3_t0 := edgeValid_g315_f3_t0
  apply valid_weighted_bound edgeWitness_g315_f3_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g315_i3) 0 := by
      simpa [m_g315_i3, edgeWitness_g315_f3_t0, Witness.reverse] using hd
    rw [delaySet_g315_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g315_i0) 0 := by
      rw [delaySet_g315_i0]
      simp
    simpa [m_g315_i0, edgeWitness_g315_f3_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g315_i0, edgeWitness_g315_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 315, edge 2 -> 1. -/
def edgeWitness_g315_f2_t1 : Witness :=
  ⟨"1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RE",
   "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---",
   [2,3,16,17,13,12,21,10,13,0,22,3],
   [4,0,1,3,2,5],[2,0,1,3,5,4],true,true,1,1⟩
theorem edgeValid_g315_f2_t1 : Valid edgeWitness_g315_f2_t1 := by decide

theorem edge_g315_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g315_i1) :
    WeightedBound B m_g315_i2 := by
  have hv : Valid edgeWitness_g315_f2_t1 := edgeValid_g315_f2_t1
  apply valid_weighted_bound edgeWitness_g315_f2_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g315_i2) 0 := by
      simpa [m_g315_i2, edgeWitness_g315_f2_t1, Witness.reverse] using hd
    rw [delaySet_g315_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g315_i1) 0 := by
      rw [delaySet_g315_i1]
      simp
    simpa [m_g315_i1, edgeWitness_g315_f2_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g315_i1, edgeWitness_g315_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 317, edge 1 -> 0. -/
def edgeWitness_g317_f1_t0 : Witness :=
  ⟨"1RB0RB_1LC1RE_1LD1LC_1RB0RF_1RD1RA_---0LC",
   "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC",
   [14,2,21,16,23,21,17,13,14,6,0,9],
   [0,1,2,4,3,5],[4,1,2,3,0,5],true,true,1,1⟩
theorem edgeValid_g317_f1_t0 : Valid edgeWitness_g317_f1_t0 := by decide

theorem edge_g317_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g317_i0) :
    WeightedBound B m_g317_i1 := by
  have hv : Valid edgeWitness_g317_f1_t0 := edgeValid_g317_f1_t0
  apply valid_weighted_bound edgeWitness_g317_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g317_i1) 0 := by
      simpa [m_g317_i1, edgeWitness_g317_f1_t0, Witness.reverse] using hd
    rw [delaySet_g317_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g317_i0) 0 := by
      rw [delaySet_g317_i0]
      simp
    simpa [m_g317_i0, edgeWitness_g317_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g317_i0, edgeWitness_g317_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 318, edge 1 -> 0. -/
def edgeWitness_g318_f1_t0 : Witness :=
  ⟨"1RB1RF_1RC0LD_1LB0RE_1RB0LB_1RA1RE_1LD---",
   "1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---",
   [14,8,15,7,20,4,17,16,14,18,19,0],
   [4,1,2,0,3,5],[0,1,2,3,4,5],true,true,1,1⟩
theorem edgeValid_g318_f1_t0 : Valid edgeWitness_g318_f1_t0 := by decide

theorem edge_g318_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g318_i0) :
    WeightedBound B m_g318_i1 := by
  have hv : Valid edgeWitness_g318_f1_t0 := edgeValid_g318_f1_t0
  apply valid_weighted_bound edgeWitness_g318_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g318_i1) 0 := by
      simpa [m_g318_i1, edgeWitness_g318_f1_t0, Witness.reverse] using hd
    rw [delaySet_g318_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g318_i0) 0 := by
      rw [delaySet_g318_i0]
      simp
    simpa [m_g318_i0, edgeWitness_g318_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g318_i0, edgeWitness_g318_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 320, edge 1 -> 0. -/
def edgeWitness_g320_f1_t0 : Witness :=
  ⟨"1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_1RE---",
   "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---",
   [2,3,16,17,14,10,21,7,14,18,13,0],
   [4,1,3,2,0,5],[2,1,3,0,4,5],true,true,1,1⟩
theorem edgeValid_g320_f1_t0 : Valid edgeWitness_g320_f1_t0 := by decide

theorem edge_g320_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g320_i0) :
    WeightedBound B m_g320_i1 := by
  have hv : Valid edgeWitness_g320_f1_t0 := edgeValid_g320_f1_t0
  apply valid_weighted_bound edgeWitness_g320_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g320_i1) 0 := by
      simpa [m_g320_i1, edgeWitness_g320_f1_t0, Witness.reverse] using hd
    rw [delaySet_g320_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g320_i0) 0 := by
      rw [delaySet_g320_i0]
      simp
    simpa [m_g320_i0, edgeWitness_g320_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g320_i0, edgeWitness_g320_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 322, edge 2 -> 0. -/
def edgeWitness_g322_f2_t0 : Witness :=
  ⟨"1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RD1LE",
   "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE",
   [2,9,10,13,22,5,23,24,15,1,23,0],
   [5,4,2,3,0,1],[3,4,2,5,0,1],false,false,1,1⟩
theorem edgeValid_g322_f2_t0 : Valid edgeWitness_g322_f2_t0 := by decide

theorem edge_g322_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g322_i0) :
    WeightedBound B m_g322_i2 := by
  have hv : Valid edgeWitness_g322_f2_t0 := edgeValid_g322_f2_t0
  apply valid_weighted_bound edgeWitness_g322_f2_t0 hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g322_i2) 0 := by
      simpa [m_g322_i2, edgeWitness_g322_f2_t0, Witness.reverse] using hd
    rw [delaySet_g322_i2] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext m_g322_i0) 0 := by
      rw [delaySet_g322_i0]
      simp
    simpa [m_g322_i0, edgeWitness_g322_f2_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [m_g322_i0, edgeWitness_g322_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 326, edge 1 -> 0. -/
def edgeWitness_g326_f1_t0 : Witness :=
  ⟨"1RB1RF_1LC0RA_1RB1LD_0LE---_1LB1LE_0LC0RB",
   "1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB",
   [2,9,21,16,14,11,6,0,21,19,15,18],
   [4,2,1,3,5,0],[1,2,3,5,4,0],false,false,1,1⟩
theorem edgeValid_g326_f1_t0 : Valid edgeWitness_g326_f1_t0 := by decide

theorem edge_g326_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g326_i0) :
    WeightedBound B m_g326_i1 := by
  have hv : Valid edgeWitness_g326_f1_t0 := edgeValid_g326_f1_t0
  apply valid_weighted_bound edgeWitness_g326_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g326_i1) 0 := by
      simpa [m_g326_i1, edgeWitness_g326_f1_t0, Witness.reverse] using hd
    rw [delaySet_g326_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g326_i0) 0 := by
      rw [delaySet_g326_i0]
      simp
    simpa [m_g326_i0, edgeWitness_g326_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [m_g326_i0, edgeWitness_g326_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 328, edge 1 -> 0. -/
def edgeWitness_g328_f1_t0 : Witness :=
  ⟨"1RB1RF_1RC1RE_1LD---_1RF0LE_0RA1LD_1RA0LF",
   "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA",
   [2,21,16,17,17,7,18,13,14,11,21,0],
   [1,3,5,2,0,4],[2,4,1,3,5,0],true,true,20,44⟩
theorem edgeValid_g328_f1_t0 : Valid edgeWitness_g328_f1_t0 := by decide

theorem edge_g328_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g328_i0) :
    WeightedBound B m_g328_i1 := by
  have hv : Valid edgeWitness_g328_f1_t0 := edgeValid_g328_f1_t0
  apply valid_weighted_bound edgeWitness_g328_f1_t0 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g328_i1) 0 := by
      simpa [m_g328_i1, edgeWitness_g328_f1_t0, Witness.reverse] using hd
    rw [delaySet_g328_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g328_i0) 0 := by
      rw [delaySet_g328_i0]
      simp
    simpa [m_g328_i0, edgeWitness_g328_f1_t0, Witness.reverse] using hmem
  · change 20 + 1 ≤ 44 + 0
    omega
  · simpa [m_g328_i0, edgeWitness_g328_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 328, edge 3 -> 2. -/
def edgeWitness_g328_f3_t2 : Witness :=
  ⟨"1RB1RF_1RC1RD_1LB---_0RA1LE_1RF0LD_1RA0LF",
   "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA",
   [2,21,16,17,17,7,18,13,14,11,22,0],
   [1,3,5,0,2,4],[2,4,1,3,5,0],true,true,24,50⟩
theorem edgeValid_g328_f3_t2 : Valid edgeWitness_g328_f3_t2 := by decide

theorem edge_g328_f3_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g328_i2) :
    WeightedBound B m_g328_i3 := by
  have hv : Valid edgeWitness_g328_f3_t2 := edgeValid_g328_f3_t2
  apply valid_weighted_bound edgeWitness_g328_f3_t2 hv B 1 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g328_i3) 0 := by
      simpa [m_g328_i3, edgeWitness_g328_f3_t2, Witness.reverse] using hd
    rw [delaySet_g328_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g328_i2) 0 := by
      rw [delaySet_g328_i2]
      simp
    simpa [m_g328_i2, edgeWitness_g328_f3_t2, Witness.reverse] using hmem
  · change 24 + 1 ≤ 50 + 0
    omega
  · simpa [m_g328_i2, edgeWitness_g328_f3_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 333, edge 3 -> 2. -/
def edgeWitness_g333_f3_t2 : Witness :=
  ⟨"1RB0LB_1RC1LC_1LD1RE_---0LA_1RB0RF_1RA0LF",
   "1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF",
   [14,3,16,22,17,9,24,13,14,8,0,11],
   [4,1,3,5,0,2],[0,1,3,5,4,2],true,true,1,1⟩
theorem edgeValid_g333_f3_t2 : Valid edgeWitness_g333_f3_t2 := by decide

theorem edge_g333_f3_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g333_i2) :
    WeightedBound B m_g333_i3 := by
  have hv : Valid edgeWitness_g333_f3_t2 := edgeValid_g333_f3_t2
  apply valid_weighted_bound edgeWitness_g333_f3_t2 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g333_i3) 0 := by
      simpa [m_g333_i3, edgeWitness_g333_f3_t2, Witness.reverse] using hd
    rw [delaySet_g333_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g333_i2) 0 := by
      rw [delaySet_g333_i2]
      simp
    simpa [m_g333_i2, edgeWitness_g333_f3_t2, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g333_i2, edgeWitness_g333_f3_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 344, edge 1 -> 0. -/
def edgeWitness_g344_f1_t0 : Witness :=
  ⟨"1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_1RC---",
   "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---",
   [14,1,21,14,13,22,23,9,21,12,19,0],
   [4,2,0,1,3,5],[1,2,0,3,4,5],false,false,1,1⟩
theorem edgeValid_g344_f1_t0 : Valid edgeWitness_g344_f1_t0 := by decide

theorem edge_g344_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g344_i0) :
    WeightedBound B m_g344_i1 := by
  have hv : Valid edgeWitness_g344_f1_t0 := edgeValid_g344_f1_t0
  apply valid_weighted_bound edgeWitness_g344_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g344_i1) 0 := by
      simpa [m_g344_i1, edgeWitness_g344_f1_t0, Witness.reverse] using hd
    rw [delaySet_g344_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g344_i0) 0 := by
      rw [delaySet_g344_i0]
      simp
    simpa [m_g344_i0, edgeWitness_g344_f1_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g344_i0, edgeWitness_g344_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 354, edge 3 -> 0. -/
def edgeWitness_g354_f3_t0 : Witness :=
  ⟨"1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF",
   "1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF",
   [2,21,0,4,23,12,21,16,19,0,13,24],
   [4,0,1,3,2,5],[3,2,4,0,1,5],false,false,3,0⟩
theorem edgeValid_g354_f3_t0 : Valid edgeWitness_g354_f3_t0 := by decide

theorem edge_g354_f3_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g354_i3) :
    WeightedBound B m_g354_i0 := by
  have hv : Valid edgeWitness_g354_f3_t0.reverse := reverse_valid edgeWitness_g354_f3_t0 (edgeValid_g354_f3_t0)
  apply valid_weighted_bound edgeWitness_g354_f3_t0.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g354_i0) 0 := by
      simpa [m_g354_i0, edgeWitness_g354_f3_t0, Witness.reverse] using hd
    rw [delaySet_g354_i0] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g354_i3) 0 := by
      rw [delaySet_g354_i3]
      simp
    simpa [m_g354_i3, edgeWitness_g354_f3_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 3 + 0
    omega
  · simpa [m_g354_i3, edgeWitness_g354_f3_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 354, edge 8 -> 4. -/
def edgeWitness_g354_f8_t4 : Witness :=
  ⟨"1RB1LA_1RC0RF_1RD---_0LE1RB_0LA0RD_1LD1RF",
   "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF",
   [2,9,22,14,1,22,23,12,21,0,15,24],
   [1,3,4,2,0,5],[4,2,0,1,3,5],false,false,0,5⟩
theorem edgeValid_g354_f8_t4 : Valid edgeWitness_g354_f8_t4 := by decide

theorem edge_g354_f8_t4_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g354_i4) :
    WeightedBound B m_g354_i8 := by
  have hv : Valid edgeWitness_g354_f8_t4 := edgeValid_g354_f8_t4
  apply valid_weighted_bound edgeWitness_g354_f8_t4 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g354_i8) 0 := by
      simpa [m_g354_i8, edgeWitness_g354_f8_t4, Witness.reverse] using hd
    rw [delaySet_g354_i8] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g354_i4) 0 := by
      rw [delaySet_g354_i4]
      simp
    simpa [m_g354_i4, edgeWitness_g354_f8_t4, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g354_i4, edgeWitness_g354_f8_t4, Witness.reverse] using h

/-- Weighted root-merge transfer for group 361, edge 1 -> 0. -/
def edgeWitness_g361_f1_t0 : Witness :=
  ⟨"1RB0LA_1RC1RF_1RD0RA_1LE0RC_1RA0LD_0RD---",
   "1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---",
   [2,0,21,4,17,8,14,5,18,11,16,13],
   [4,5,3,1,2,0],[1,2,4,5,3,0],true,false,0,4⟩
theorem edgeValid_g361_f1_t0 : Valid edgeWitness_g361_f1_t0 := by decide

theorem edge_g361_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g361_i0) :
    WeightedBound B m_g361_i1 := by
  have hv : Valid edgeWitness_g361_f1_t0 := edgeValid_g361_f1_t0
  apply valid_weighted_bound edgeWitness_g361_f1_t0 hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g361_i1) 0 := by
      simpa [m_g361_i1, edgeWitness_g361_f1_t0, Witness.reverse] using hd
    rw [delaySet_g361_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext m_g361_i0) 0 := by
      rw [delaySet_g361_i0]
      simp
    simpa [m_g361_i0, edgeWitness_g361_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 4 + 1
    omega
  · simpa [m_g361_i0, edgeWitness_g361_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 363, edge 1 -> 0. -/
def edgeWitness_g363_f1_t0 : Witness :=
  ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LB---",
   "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---",
   [2,7,9,4,23,1,15,18,14,7,17,0],
   [2,4,1,3,0,5],[4,1,2,0,3,5],false,true,0,5⟩
theorem edgeValid_g363_f1_t0 : Valid edgeWitness_g363_f1_t0 := by decide

theorem edge_g363_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g363_i0) :
    WeightedBound B m_g363_i1 := by
  have hv : Valid edgeWitness_g363_f1_t0 := edgeValid_g363_f1_t0
  apply valid_weighted_bound edgeWitness_g363_f1_t0 hv B 2 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g363_i1) 0 := by
      simpa [m_g363_i1, edgeWitness_g363_f1_t0, Witness.reverse] using hd
    rw [delaySet_g363_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g363_i0) 0 := by
      rw [delaySet_g363_i0]
      simp
    simpa [m_g363_i0, edgeWitness_g363_f1_t0, Witness.reverse] using hmem
  · change 0 + 2 ≤ 5 + 0
    omega
  · simpa [m_g363_i0, edgeWitness_g363_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 368, edge 2 -> 1. -/
def edgeWitness_g368_f2_t1 : Witness :=
  ⟨"1RB0LA_1RC1RA_1RD1RF_1LE---_1RA0LF_0RB1LE",
   "1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB",
   [2,21,16,17,17,7,18,13,14,11,21,0],
   [4,1,3,5,2,0],[5,2,4,1,3,0],true,false,0,4⟩
theorem edgeValid_g368_f2_t1 : Valid edgeWitness_g368_f2_t1 := by decide

theorem edge_g368_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g368_i1) :
    WeightedBound B m_g368_i2 := by
  have hv : Valid edgeWitness_g368_f2_t1 := edgeValid_g368_f2_t1
  apply valid_weighted_bound edgeWitness_g368_f2_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g368_i2) 0 := by
      simpa [m_g368_i2, edgeWitness_g368_f2_t1, Witness.reverse] using hd
    rw [delaySet_g368_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g368_i1) 0 := by
      rw [delaySet_g368_i1]
      simp
    simpa [m_g368_i1, edgeWitness_g368_f2_t1, Witness.reverse] using hmem
  · change 0 + 0 ≤ 4 + 0
    omega
  · simpa [m_g368_i1, edgeWitness_g368_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 369, edge 4 -> 1. -/
def edgeWitness_g369_f4_t1 : Witness :=
  ⟨"1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB0RE_1LD---",
   "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---",
   [2,3,10,11,13,3,24,7,22,0,13,20],
   [5,0,1,3,2,4],[2,0,1,3,5,4],true,true,1,1⟩
theorem edgeValid_g369_f4_t1 : Valid edgeWitness_g369_f4_t1 := by decide

theorem edge_g369_f4_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g369_i1) :
    WeightedBound B m_g369_i4 := by
  have hv : Valid edgeWitness_g369_f4_t1 := edgeValid_g369_f4_t1
  apply valid_weighted_bound edgeWitness_g369_f4_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g369_i4) 0 := by
      simpa [m_g369_i4, edgeWitness_g369_f4_t1, Witness.reverse] using hd
    rw [delaySet_g369_i4] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g369_i1) 0 := by
      rw [delaySet_g369_i1]
      simp
    simpa [m_g369_i1, edgeWitness_g369_f4_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g369_i1, edgeWitness_g369_f4_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 370, edge 1 -> 0. -/
def edgeWitness_g370_f1_t0 : Witness :=
  ⟨"1RB1RA_1LC0RA_1RE1LD_1LE0LD_1RF0LB_---1RE",
   "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC",
   [14,1,21,4,0,20,17,12,20,13,22,24],
   [5,3,4,0,1,2],[3,4,1,5,0,2],false,true,0,4⟩
theorem edgeValid_g370_f1_t0 : Valid edgeWitness_g370_f1_t0 := by decide

theorem edge_g370_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g370_i0) :
    WeightedBound B m_g370_i1 := by
  have hv : Valid edgeWitness_g370_f1_t0 := edgeValid_g370_f1_t0
  apply valid_weighted_bound edgeWitness_g370_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g370_i1) 0 := by
      simpa [m_g370_i1, edgeWitness_g370_f1_t0, Witness.reverse] using hd
    rw [delaySet_g370_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g370_i0) 0 := by
      rw [delaySet_g370_i0]
      simp
    simpa [m_g370_i0, edgeWitness_g370_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 4 + 0
    omega
  · simpa [m_g370_i0, edgeWitness_g370_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 395, edge 3 -> 2. -/
def edgeWitness_g395_f3_t2 : Witness :=
  ⟨"1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_1RB1RA",
   "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---",
   [2,1,20,9,13,22,23,9,21,24,21,0],
   [5,2,0,1,3,4],[4,2,0,1,3,5],false,false,1,1⟩
theorem edgeValid_g395_f3_t2 : Valid edgeWitness_g395_f3_t2 := by decide

theorem edge_g395_f3_t2_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g395_i2) :
    WeightedBound B m_g395_i3 := by
  have hv : Valid edgeWitness_g395_f3_t2 := edgeValid_g395_f3_t2
  apply valid_weighted_bound edgeWitness_g395_f3_t2 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g395_i3) 0 := by
      simpa [m_g395_i3, edgeWitness_g395_f3_t2, Witness.reverse] using hd
    rw [delaySet_g395_i3] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g395_i2) 0 := by
      rw [delaySet_g395_i2]
      simp
    simpa [m_g395_i2, edgeWitness_g395_f3_t2, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g395_i2, edgeWitness_g395_f3_t2, Witness.reverse] using h

/-- Weighted root-merge transfer for group 421, edge 2 -> 0. -/
def edgeWitness_g421_f2_t0 : Witness :=
  ⟨"1RB0LE_1RC---_1RD1RC_1LA0RA_0RB0LF_1RD1LF",
   "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF",
   [2,9,16,0,17,21,17,16,24,6,14,7],
   [5,1,3,4,0,2],[3,4,5,0,1,2],true,true,2,6⟩
theorem edgeValid_g421_f2_t0 : Valid edgeWitness_g421_f2_t0 := by decide

theorem edge_g421_f2_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g421_i0) :
    WeightedBound B m_g421_i2 := by
  have hv : Valid edgeWitness_g421_f2_t0 := edgeValid_g421_f2_t0
  apply valid_weighted_bound edgeWitness_g421_f2_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g421_i2) 0 := by
      simpa [m_g421_i2, edgeWitness_g421_f2_t0, Witness.reverse] using hd
    rw [delaySet_g421_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g421_i0) 0 := by
      rw [delaySet_g421_i0]
      simp
    simpa [m_g421_i0, edgeWitness_g421_f2_t0, Witness.reverse] using hmem
  · change 2 + 0 ≤ 6 + 0
    omega
  · simpa [m_g421_i0, edgeWitness_g421_f2_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 421, edge 4 -> 0. -/
def edgeWitness_g421_f4_t0 : Witness :=
  ⟨"1RB1LA_1LC0RC_1RE0LD_0RE0LA_1RF---_1RB1RF",
   "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF",
   [2,9,16,0,17,21,17,16,24,6,14,7],
   [2,4,5,0,1,3],[3,4,5,0,1,2],true,true,1,1⟩
theorem edgeValid_g421_f4_t0 : Valid edgeWitness_g421_f4_t0 := by decide

theorem edge_g421_f4_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g421_i0) :
    WeightedBound B m_g421_i4 := by
  have hv : Valid edgeWitness_g421_f4_t0 := edgeValid_g421_f4_t0
  apply valid_weighted_bound edgeWitness_g421_f4_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g421_i4) 0 := by
      simpa [m_g421_i4, edgeWitness_g421_f4_t0, Witness.reverse] using hd
    rw [delaySet_g421_i4] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g421_i0) 0 := by
      rw [delaySet_g421_i0]
      simp
    simpa [m_g421_i0, edgeWitness_g421_f4_t0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g421_i0, edgeWitness_g421_f4_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 421, edge 5 -> 1. -/
def edgeWitness_g421_f5_t1 : Witness :=
  ⟨"1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---",
   "1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF",
   [2,13,20,15,16,11,13,0,13,12,3,24],
   [4,0,1,2,5,3],[3,0,1,2,4,5],true,true,1,1⟩
theorem edgeValid_g421_f5_t1 : Valid edgeWitness_g421_f5_t1 := by decide

theorem edge_g421_f5_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g421_i1) :
    WeightedBound B m_g421_i5 := by
  have hv : Valid edgeWitness_g421_f5_t1 := edgeValid_g421_f5_t1
  apply valid_weighted_bound edgeWitness_g421_f5_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g421_i5) 0 := by
      simpa [m_g421_i5, edgeWitness_g421_f5_t1, Witness.reverse] using hd
    rw [delaySet_g421_i5] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g421_i1) 0 := by
      rw [delaySet_g421_i1]
      simp
    simpa [m_g421_i1, edgeWitness_g421_f5_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g421_i1, edgeWitness_g421_f5_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 421, edge 7 -> 3. -/
def edgeWitness_g421_f7_t3 : Witness :=
  ⟨"1RB---_0LC1LB_1RC1LD_1LA0RE_1LB0RF_0LD1RF",
   "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---",
   [2,13,20,15,16,11,19,0,13,12,3,24],
   [3,0,1,2,4,5],[4,0,1,2,5,3],false,true,5,11⟩
theorem edgeValid_g421_f7_t3 : Valid edgeWitness_g421_f7_t3 := by decide

theorem edge_g421_f7_t3_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g421_i3) :
    WeightedBound B m_g421_i7 := by
  have hv : Valid edgeWitness_g421_f7_t3 := edgeValid_g421_f7_t3
  apply valid_weighted_bound edgeWitness_g421_f7_t3 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g421_i7) 0 := by
      simpa [m_g421_i7, edgeWitness_g421_f7_t3, Witness.reverse] using hd
    rw [delaySet_g421_i7] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g421_i3) 0 := by
      rw [delaySet_g421_i3]
      simp
    simpa [m_g421_i3, edgeWitness_g421_f7_t3, Witness.reverse] using hmem
  · change 5 + 0 ≤ 11 + 0
    omega
  · simpa [m_g421_i3, edgeWitness_g421_f7_t3, Witness.reverse] using h

/-- Weighted root-merge transfer for group 452, edge 1 -> 0. -/
def edgeWitness_g452_f1_t0 : Witness :=
  ⟨"1RB1LD_1RC0LF_1LA0RA_0RC0LE_1LA0LC_---1LB",
   "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA",
   [2,9,22,4,22,8,17,19,14,12,0,23],
   [3,4,1,0,2,5],[4,1,3,0,2,5],true,true,0,8⟩
theorem edgeValid_g452_f1_t0 : Valid edgeWitness_g452_f1_t0 := by decide

theorem edge_g452_f1_t0_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g452_i0) :
    WeightedBound B m_g452_i1 := by
  have hv : Valid edgeWitness_g452_f1_t0 := edgeValid_g452_f1_t0
  apply valid_weighted_bound edgeWitness_g452_f1_t0 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g452_i1) 0 := by
      simpa [m_g452_i1, edgeWitness_g452_f1_t0, Witness.reverse] using hd
    rw [delaySet_g452_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g452_i0) 0 := by
      rw [delaySet_g452_i0]
      simp
    simpa [m_g452_i0, edgeWitness_g452_f1_t0, Witness.reverse] using hmem
  · change 0 + 0 ≤ 8 + 0
    omega
  · simpa [m_g452_i0, edgeWitness_g452_f1_t0, Witness.reverse] using h

/-- Weighted root-merge transfer for group 455, edge 2 -> 1. -/
def edgeWitness_g455_f2_t1 : Witness :=
  ⟨"1RB1RC_1LC1LA_0RE1LD_1LA0LB_---1RF_1RA0RF",
   "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RE0RA",
   [2,21,0,16,23,12,17,4,18,13,19,23],
   [4,5,0,2,1,3],[5,0,1,3,4,2],true,false,16,10⟩
theorem edgeValid_g455_f2_t1 : Valid edgeWitness_g455_f2_t1 := by decide

theorem edge_g455_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g455_i2) :
    WeightedBound B m_g455_i1 := by
  have hv : Valid edgeWitness_g455_f2_t1.reverse := reverse_valid edgeWitness_g455_f2_t1 (edgeValid_g455_f2_t1)
  apply valid_weighted_bound edgeWitness_g455_f2_t1.reverse hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g455_i1) 0 := by
      simpa [m_g455_i1, edgeWitness_g455_f2_t1, Witness.reverse] using hd
    rw [delaySet_g455_i1] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g455_i2) 0 := by
      rw [delaySet_g455_i2]
      simp
    simpa [m_g455_i2, edgeWitness_g455_f2_t1, Witness.reverse] using hmem
  · change 10 + 0 ≤ 16 + 0
    omega
  · simpa [m_g455_i2, edgeWitness_g455_f2_t1, Witness.reverse] using h

/-- Weighted root-merge transfer for group 462, edge 2 -> 1. -/
def edgeWitness_g462_f2_t1 : Witness :=
  ⟨"1RB1LF_1LC1RD_0LE1LA_1RB0RB_---1LD_1LA0LC",
   "1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC",
   [2,15,0,16,23,18,23,11,13,22,15,1],
   [2,4,0,3,1,5],[3,4,0,2,1,5],false,false,1,1⟩
theorem edgeValid_g462_f2_t1 : Valid edgeWitness_g462_f2_t1 := by decide

theorem edge_g462_f2_t1_WeightedTransfer (B : Nat)
    (h : WeightedBound B m_g462_i1) :
    WeightedBound B m_g462_i2 := by
  have hv : Valid edgeWitness_g462_f2_t1 := edgeValid_g462_f2_t1
  apply valid_weighted_bound edgeWitness_g462_f2_t1 hv B 0 0
  · intro d hd
    have hd' : d ∈ delays (zeroNext m_g462_i2) 0 := by
      simpa [m_g462_i2, edgeWitness_g462_f2_t1, Witness.reverse] using hd
    rw [delaySet_g462_i2] at hd'
    simp at hd'
    omega
  · have hmem : 0 ∈ delays (zeroNext m_g462_i1) 0 := by
      rw [delaySet_g462_i1]
      simp
    simpa [m_g462_i1, edgeWitness_g462_f2_t1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 0
    omega
  · simpa [m_g462_i1, edgeWitness_g462_f2_t1, Witness.reverse] using h

#print axioms edge_g7_f16_t1_WeightedTransfer
#print axioms edge_g7_f13_t9_WeightedTransfer
#print axioms edge_g7_f10_t3_WeightedTransfer
#print axioms edge_g7_f5_t4_WeightedTransfer
#print axioms edge_g7_f14_t6_WeightedTransfer
#print axioms edge_g7_f18_t8_WeightedTransfer
#print axioms edge_g9_f1_t0_WeightedTransfer
#print axioms edge_g12_f1_t0_WeightedTransfer
#print axioms edge_g12_f2_t1_WeightedTransfer
#print axioms edge_g13_f3_t2_WeightedTransfer
#print axioms edge_g20_f1_t0_WeightedTransfer
#print axioms edge_g23_f1_t0_WeightedTransfer
#print axioms edge_g28_f1_t0_WeightedTransfer
#print axioms edge_g31_f3_t0_WeightedTransfer
#print axioms edge_g31_f19_t1_WeightedTransfer
#print axioms edge_g31_f6_t2_WeightedTransfer
#print axioms edge_g31_f24_t2_WeightedTransfer
#print axioms edge_g31_f18_t5_WeightedTransfer
#print axioms edge_g31_f23_t10_WeightedTransfer
#print axioms edge_g31_f15_t11_WeightedTransfer
#print axioms edge_g31_f21_t20_WeightedTransfer
#print axioms edge_g32_f1_t0_WeightedTransfer
#print axioms edge_g35_f1_t0_WeightedTransfer
#print axioms edge_g37_f3_t0_WeightedTransfer
#print axioms edge_g38_f1_t0_WeightedTransfer
#print axioms edge_g38_f2_t0_WeightedTransfer
#print axioms edge_g39_f1_t0_WeightedTransfer
#print axioms edge_g40_f1_t0_WeightedTransfer
#print axioms edge_g46_f1_t0_WeightedTransfer
#print axioms edge_g55_f1_t0_WeightedTransfer
#print axioms edge_g59_f1_t0_WeightedTransfer
#print axioms edge_g61_f2_t0_WeightedTransfer
#print axioms edge_g62_f1_t0_WeightedTransfer
#print axioms edge_g66_f1_t0_WeightedTransfer
#print axioms edge_g68_f1_t0_WeightedTransfer
#print axioms edge_g70_f31_t27_WeightedTransfer
#print axioms edge_g70_f10_t1_WeightedTransfer
#print axioms edge_g70_f34_t2_WeightedTransfer
#print axioms edge_g70_f42_t5_WeightedTransfer
#print axioms edge_g70_f28_t3_WeightedTransfer
#print axioms edge_g70_f30_t3_WeightedTransfer
#print axioms edge_g70_f26_t6_WeightedTransfer
#print axioms edge_g70_f50_t26_WeightedTransfer
#print axioms edge_g70_f8_t7_WeightedTransfer
#print axioms edge_g70_f47_t13_WeightedTransfer
#print axioms edge_g70_f49_t48_WeightedTransfer
#print axioms edge_g70_f20_t12_WeightedTransfer
#print axioms edge_g70_f22_t18_WeightedTransfer
#print axioms edge_g70_f43_t25_WeightedTransfer
#print axioms edge_g70_f46_t29_WeightedTransfer
#print axioms edge_g70_f44_t32_WeightedTransfer
#print axioms edge_g70_f51_t38_WeightedTransfer
#print axioms edge_g70_f36_t35_WeightedTransfer
#print axioms edge_g70_f39_t36_WeightedTransfer
#print axioms edge_g73_f1_t0_WeightedTransfer
#print axioms edge_g76_f1_t0_WeightedTransfer
#print axioms edge_g89_f2_t1_WeightedTransfer
#print axioms edge_g93_f1_t0_WeightedTransfer
#print axioms edge_g94_f1_t0_WeightedTransfer
#print axioms edge_g97_f1_t0_WeightedTransfer
#print axioms edge_g98_f1_t0_WeightedTransfer
#print axioms edge_g98_f2_t1_WeightedTransfer
#print axioms edge_g101_f1_t0_WeightedTransfer
#print axioms edge_g106_f1_t0_WeightedTransfer
#print axioms edge_g106_f2_t0_WeightedTransfer
#print axioms edge_g107_f1_t0_WeightedTransfer
#print axioms edge_g108_f1_t0_WeightedTransfer
#print axioms edge_g109_f2_t0_WeightedTransfer
#print axioms edge_g109_f3_t1_WeightedTransfer
#print axioms edge_g117_f1_t0_WeightedTransfer
#print axioms edge_g120_f1_t0_WeightedTransfer
#print axioms edge_g121_f1_t0_WeightedTransfer
#print axioms edge_g125_f1_t0_WeightedTransfer
#print axioms edge_g125_f4_t1_WeightedTransfer
#print axioms edge_g125_f3_t2_WeightedTransfer
#print axioms edge_g127_f1_t0_WeightedTransfer
#print axioms edge_g128_f1_t0_WeightedTransfer
#print axioms edge_g131_f5_t4_WeightedTransfer
#print axioms edge_g138_f1_t0_WeightedTransfer
#print axioms edge_g139_f29_t0_WeightedTransfer
#print axioms edge_g139_f13_t1_WeightedTransfer
#print axioms edge_g139_f30_t20_WeightedTransfer
#print axioms edge_g139_f23_t3_WeightedTransfer
#print axioms edge_g139_f10_t4_WeightedTransfer
#print axioms edge_g139_f31_t5_WeightedTransfer
#print axioms edge_g139_f7_t6_WeightedTransfer
#print axioms edge_g139_f26_t24_WeightedTransfer
#print axioms edge_g139_f27_t9_WeightedTransfer
#print axioms edge_g139_f21_t14_WeightedTransfer
#print axioms edge_g140_f1_t0_WeightedTransfer
#print axioms edge_g141_f1_t0_WeightedTransfer
#print axioms edge_g142_f1_t0_WeightedTransfer
#print axioms edge_g146_f2_t0_WeightedTransfer
#print axioms edge_g146_f4_t1_WeightedTransfer
#print axioms edge_g146_f5_t3_WeightedTransfer
#print axioms edge_g150_f1_t0_WeightedTransfer
#print axioms edge_g167_f1_t0_WeightedTransfer
#print axioms edge_g173_f1_t0_WeightedTransfer
#print axioms edge_g173_f2_t0_WeightedTransfer
#print axioms edge_g176_f1_t0_WeightedTransfer
#print axioms edge_g177_f1_t0_WeightedTransfer
#print axioms edge_g177_f6_t2_WeightedTransfer
#print axioms edge_g177_f7_t4_WeightedTransfer
#print axioms edge_g177_f13_t4_WeightedTransfer
#print axioms edge_g177_f15_t10_WeightedTransfer
#print axioms edge_g188_f3_t2_WeightedTransfer
#print axioms edge_g191_f1_t0_WeightedTransfer
#print axioms edge_g191_f3_t2_WeightedTransfer
#print axioms edge_g192_f19_t0_WeightedTransfer
#print axioms edge_g192_f6_t1_WeightedTransfer
#print axioms edge_g192_f17_t1_WeightedTransfer
#print axioms edge_g192_f25_t11_WeightedTransfer
#print axioms edge_g192_f15_t3_WeightedTransfer
#print axioms edge_g192_f24_t15_WeightedTransfer
#print axioms edge_g192_f22_t4_WeightedTransfer
#print axioms edge_g192_f23_t5_WeightedTransfer
#print axioms edge_g192_f16_t7_WeightedTransfer
#print axioms edge_g192_f20_t9_WeightedTransfer
#print axioms edge_g195_f3_t0_WeightedTransfer
#print axioms edge_g195_f2_t1_WeightedTransfer
#print axioms edge_g201_f1_t0_WeightedTransfer
#print axioms edge_g203_f2_t0_WeightedTransfer
#print axioms edge_g203_f3_t1_WeightedTransfer
#print axioms edge_g204_f4_t0_WeightedTransfer
#print axioms edge_g204_f5_t2_WeightedTransfer
#print axioms edge_g204_f6_t3_WeightedTransfer
#print axioms edge_g205_f1_t0_WeightedTransfer
#print axioms edge_g205_f2_t0_WeightedTransfer
#print axioms edge_g205_f3_t1_WeightedTransfer
#print axioms edge_g206_f1_t0_WeightedTransfer
#print axioms edge_g211_f1_t0_WeightedTransfer
#print axioms edge_g217_f1_t0_WeightedTransfer
#print axioms edge_g218_f1_t0_WeightedTransfer
#print axioms edge_g226_f1_t0_WeightedTransfer
#print axioms edge_g231_f1_t0_WeightedTransfer
#print axioms edge_g232_f1_t0_WeightedTransfer
#print axioms edge_g236_f3_t0_WeightedTransfer
#print axioms edge_g236_f4_t1_WeightedTransfer
#print axioms edge_g236_f5_t2_WeightedTransfer
#print axioms edge_g237_f1_t0_WeightedTransfer
#print axioms edge_g238_f3_t0_WeightedTransfer
#print axioms edge_g238_f2_t1_WeightedTransfer
#print axioms edge_g246_f1_t0_WeightedTransfer
#print axioms edge_g252_f1_t0_WeightedTransfer
#print axioms edge_g255_f1_t0_WeightedTransfer
#print axioms edge_g259_f1_t0_WeightedTransfer
#print axioms edge_g260_f1_t0_WeightedTransfer
#print axioms edge_g265_f3_t0_WeightedTransfer
#print axioms edge_g265_f9_t1_WeightedTransfer
#print axioms edge_g265_f11_t1_WeightedTransfer
#print axioms edge_g265_f12_t2_WeightedTransfer
#print axioms edge_g265_f13_t2_WeightedTransfer
#print axioms edge_g265_f6_t4_WeightedTransfer
#print axioms edge_g265_f7_t5_WeightedTransfer
#print axioms edge_g265_f14_t7_WeightedTransfer
#print axioms edge_g265_f10_t8_WeightedTransfer
#print axioms edge_g271_f1_t0_WeightedTransfer
#print axioms edge_g276_f1_t0_WeightedTransfer
#print axioms edge_g289_f1_t0_WeightedTransfer
#print axioms edge_g297_f4_t3_WeightedTransfer
#print axioms edge_g297_f7_t6_WeightedTransfer
#print axioms edge_g303_f1_t0_WeightedTransfer
#print axioms edge_g315_f3_t0_WeightedTransfer
#print axioms edge_g315_f2_t1_WeightedTransfer
#print axioms edge_g317_f1_t0_WeightedTransfer
#print axioms edge_g318_f1_t0_WeightedTransfer
#print axioms edge_g320_f1_t0_WeightedTransfer
#print axioms edge_g322_f2_t0_WeightedTransfer
#print axioms edge_g326_f1_t0_WeightedTransfer
#print axioms edge_g328_f1_t0_WeightedTransfer
#print axioms edge_g328_f3_t2_WeightedTransfer
#print axioms edge_g333_f3_t2_WeightedTransfer
#print axioms edge_g344_f1_t0_WeightedTransfer
#print axioms edge_g354_f3_t0_WeightedTransfer
#print axioms edge_g354_f8_t4_WeightedTransfer
#print axioms edge_g361_f1_t0_WeightedTransfer
#print axioms edge_g363_f1_t0_WeightedTransfer
#print axioms edge_g368_f2_t1_WeightedTransfer
#print axioms edge_g369_f4_t1_WeightedTransfer
#print axioms edge_g370_f1_t0_WeightedTransfer
#print axioms edge_g395_f3_t2_WeightedTransfer
#print axioms edge_g421_f2_t0_WeightedTransfer
#print axioms edge_g421_f4_t0_WeightedTransfer
#print axioms edge_g421_f5_t1_WeightedTransfer
#print axioms edge_g421_f7_t3_WeightedTransfer
#print axioms edge_g452_f1_t0_WeightedTransfer
#print axioms edge_g455_f2_t1_WeightedTransfer
#print axioms edge_g462_f2_t1_WeightedTransfer

end BB6.RosterMerge
