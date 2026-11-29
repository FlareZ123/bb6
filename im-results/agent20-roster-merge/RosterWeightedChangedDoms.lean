import RosterWeighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

/-- Exact root merge in group 31; the weighted dominator has delay 2. -/
def changedWitness_g31_i16 : Witness :=
  ⟨"1RB---_1LC0RF_0RA0LD_1LE1LF_1RB0LF_0LC0RA",
   "1RB0LE_1LC0RE_0RF0LD_1LA1LE_0LC0RF_1RB---",
   [2,9,9,4,23,0,18,13,14,7,23,1],
   [2,4,1,3,5,0],[5,4,1,3,0,2],false,false,1,1⟩

def changedSource_g31_i16 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g31_i16.first)
def changedTarget_g31_i16 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g31_i16.second)

theorem changedValid_g31_i16 : Valid changedWitness_g31_i16 := by decide
theorem changedSourceDelays_g31_i16 :
    delays (zeroNext changedSource_g31_i16) 0 = [0,1,2] := by decide
theorem changedTargetDelays_g31_i16 :
    delays (zeroNext changedTarget_g31_i16) 0 = [0] := by decide

theorem weightedTransfer_g31_i16 (B : Nat)
    (h : WeightedBound B changedSource_g31_i16) :
    WeightedBound B changedTarget_g31_i16 := by
  have hv : Valid changedWitness_g31_i16.reverse :=
    reverse_valid changedWitness_g31_i16 changedValid_g31_i16
  apply valid_weighted_bound changedWitness_g31_i16.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g31_i16) 0 := by
      simpa [changedTarget_g31_i16, changedWitness_g31_i16, Witness.reverse] using hd
    rw [changedTargetDelays_g31_i16] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext changedSource_g31_i16) 0 := by
      rw [changedSourceDelays_g31_i16]
      simp
    simpa [changedSource_g31_i16, changedWitness_g31_i16, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [changedSource_g31_i16, changedWitness_g31_i16, Witness.reverse] using h

/-- Exact root merge in group 49; the weighted dominator has delay 1. -/
def changedWitness_g49_i0 : Witness :=
  ⟨"1RB1LA_0LA0RC_0RD0RE_1LC1RD_1LE1LF_1LB---",
   "1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA",
   [2,3,19,14,21,22,23,0,12,1,17,24],
   [5,4,0,1,2,3],[3,4,5,0,1,2],true,false,7,7⟩

def changedSource_g49_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g49_i0.first)
def changedTarget_g49_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g49_i0.second)

theorem changedValid_g49_i0 : Valid changedWitness_g49_i0 := by decide
theorem changedSourceDelays_g49_i0 :
    delays (zeroNext changedSource_g49_i0) 0 = [0,1] := by decide
theorem changedTargetDelays_g49_i0 :
    delays (zeroNext changedTarget_g49_i0) 0 = [0] := by decide

theorem weightedTransfer_g49_i0 (B : Nat)
    (h : WeightedBound B changedSource_g49_i0) :
    WeightedBound B changedTarget_g49_i0 := by
  have hv : Valid changedWitness_g49_i0.reverse :=
    reverse_valid changedWitness_g49_i0 changedValid_g49_i0
  apply valid_weighted_bound changedWitness_g49_i0.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g49_i0) 0 := by
      simpa [changedTarget_g49_i0, changedWitness_g49_i0, Witness.reverse] using hd
    rw [changedTargetDelays_g49_i0] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext changedSource_g49_i0) 0 := by
      rw [changedSourceDelays_g49_i0]
      simp
    simpa [changedSource_g49_i0, changedWitness_g49_i0, Witness.reverse] using hmem
  · change 7 + 0 ≤ 7 + 1
    omega
  · simpa [changedSource_g49_i0, changedWitness_g49_i0, Witness.reverse] using h

/-- Exact root merge in group 70; the weighted dominator has delay 2. -/
def changedWitness_g70_i4 : Witness :=
  ⟨"1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RE",
   "1RB0LE_1LC0RE_0RF0LD_1LA1LF_0LC0RA_1RB---",
   [2,9,10,5,24,1,24,0,15,16,14,7],
   [3,5,1,4,2,0],[2,5,1,4,0,3],false,false,1,1⟩

def changedSource_g70_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g70_i4.first)
def changedTarget_g70_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g70_i4.second)

theorem changedValid_g70_i4 : Valid changedWitness_g70_i4 := by decide
theorem changedSourceDelays_g70_i4 :
    delays (zeroNext changedSource_g70_i4) 0 = [0,1,2] := by decide
theorem changedTargetDelays_g70_i4 :
    delays (zeroNext changedTarget_g70_i4) 0 = [0] := by decide

theorem weightedTransfer_g70_i4 (B : Nat)
    (h : WeightedBound B changedSource_g70_i4) :
    WeightedBound B changedTarget_g70_i4 := by
  have hv : Valid changedWitness_g70_i4.reverse :=
    reverse_valid changedWitness_g70_i4 changedValid_g70_i4
  apply valid_weighted_bound changedWitness_g70_i4.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g70_i4) 0 := by
      simpa [changedTarget_g70_i4, changedWitness_g70_i4, Witness.reverse] using hd
    rw [changedTargetDelays_g70_i4] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext changedSource_g70_i4) 0 := by
      rw [changedSourceDelays_g70_i4]
      simp
    simpa [changedSource_g70_i4, changedWitness_g70_i4, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [changedSource_g70_i4, changedWitness_g70_i4, Witness.reverse] using h

/-- Exact root merge in group 70; the weighted dominator has delay 2. -/
def changedWitness_g70_i11 : Witness :=
  ⟨"1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RF",
   "1RB0LE_1LC0RE_0RF0LD_1LA1LF_0LC0RE_1RB---",
   [2,7,9,4,23,0,18,15,14,7,23,1],
   [2,4,1,3,5,0],[5,4,1,3,0,2],false,false,1,1⟩

def changedSource_g70_i11 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g70_i11.first)
def changedTarget_g70_i11 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g70_i11.second)

theorem changedValid_g70_i11 : Valid changedWitness_g70_i11 := by decide
theorem changedSourceDelays_g70_i11 :
    delays (zeroNext changedSource_g70_i11) 0 = [0,1,2] := by decide
theorem changedTargetDelays_g70_i11 :
    delays (zeroNext changedTarget_g70_i11) 0 = [0] := by decide

theorem weightedTransfer_g70_i11 (B : Nat)
    (h : WeightedBound B changedSource_g70_i11) :
    WeightedBound B changedTarget_g70_i11 := by
  have hv : Valid changedWitness_g70_i11.reverse :=
    reverse_valid changedWitness_g70_i11 changedValid_g70_i11
  apply valid_weighted_bound changedWitness_g70_i11.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g70_i11) 0 := by
      simpa [changedTarget_g70_i11, changedWitness_g70_i11, Witness.reverse] using hd
    rw [changedTargetDelays_g70_i11] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext changedSource_g70_i11) 0 := by
      rw [changedSourceDelays_g70_i11]
      simp
    simpa [changedSource_g70_i11, changedWitness_g70_i11, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [changedSource_g70_i11, changedWitness_g70_i11, Witness.reverse] using h

/-- Exact root merge in group 118; the weighted dominator has delay 2. -/
def changedWitness_g118_i0 : Witness :=
  ⟨"1RB1RF_0LC0RE_1LD1LB_1RB0LB_0RF---_0RA1RE",
   "1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE",
   [2,9,16,13,11,0,19,1,12,21,19,23],
   [5,0,1,3,2,4],[3,0,1,2,4,5],false,false,1,1⟩

def changedSource_g118_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g118_i0.first)
def changedTarget_g118_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g118_i0.second)

theorem changedValid_g118_i0 : Valid changedWitness_g118_i0 := by decide
theorem changedSourceDelays_g118_i0 :
    delays (zeroNext changedSource_g118_i0) 0 = [0,1,2] := by decide
theorem changedTargetDelays_g118_i0 :
    delays (zeroNext changedTarget_g118_i0) 0 = [0] := by decide

theorem weightedTransfer_g118_i0 (B : Nat)
    (h : WeightedBound B changedSource_g118_i0) :
    WeightedBound B changedTarget_g118_i0 := by
  have hv : Valid changedWitness_g118_i0.reverse :=
    reverse_valid changedWitness_g118_i0 changedValid_g118_i0
  apply valid_weighted_bound changedWitness_g118_i0.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g118_i0) 0 := by
      simpa [changedTarget_g118_i0, changedWitness_g118_i0, Witness.reverse] using hd
    rw [changedTargetDelays_g118_i0] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext changedSource_g118_i0) 0 := by
      rw [changedSourceDelays_g118_i0]
      simp
    simpa [changedSource_g118_i0, changedWitness_g118_i0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [changedSource_g118_i0, changedWitness_g118_i0, Witness.reverse] using h

/-- Exact root merge in group 177; the weighted dominator has delay 2. -/
def changedWitness_g177_i5 : Witness :=
  ⟨"1RB---_1LC0RF_0RA0LD_1LE1RB_1RB0LF_0LC0RA",
   "1RB0LE_1LC0RE_0RF0LD_1LA1RB_0LC0RF_1RB---",
   [2,9,9,4,23,0,18,23,14,7,23,1],
   [2,4,1,3,5,0],[5,4,1,3,0,2],false,false,1,1⟩

def changedSource_g177_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g177_i5.first)
def changedTarget_g177_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g177_i5.second)

theorem changedValid_g177_i5 : Valid changedWitness_g177_i5 := by decide
theorem changedSourceDelays_g177_i5 :
    delays (zeroNext changedSource_g177_i5) 0 = [0,1,2] := by decide
theorem changedTargetDelays_g177_i5 :
    delays (zeroNext changedTarget_g177_i5) 0 = [0] := by decide

theorem weightedTransfer_g177_i5 (B : Nat)
    (h : WeightedBound B changedSource_g177_i5) :
    WeightedBound B changedTarget_g177_i5 := by
  have hv : Valid changedWitness_g177_i5.reverse :=
    reverse_valid changedWitness_g177_i5 changedValid_g177_i5
  apply valid_weighted_bound changedWitness_g177_i5.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g177_i5) 0 := by
      simpa [changedTarget_g177_i5, changedWitness_g177_i5, Witness.reverse] using hd
    rw [changedTargetDelays_g177_i5] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext changedSource_g177_i5) 0 := by
      rw [changedSourceDelays_g177_i5]
      simp
    simpa [changedSource_g177_i5, changedWitness_g177_i5, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [changedSource_g177_i5, changedWitness_g177_i5, Witness.reverse] using h

/-- Exact root merge in group 267; the weighted dominator has delay 1. -/
def changedWitness_g267_i0 : Witness :=
  ⟨"1RB0LD_0RC1RE_1RD1RF_1LA0LF_1RB---_0RA0LC",
   "1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC",
   [2,9,16,11,17,13,3,18,20,7,16,0],
   [1,3,2,4,5,0],[5,3,2,4,1,0],true,true,1,1⟩

def changedSource_g267_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g267_i0.first)
def changedTarget_g267_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g267_i0.second)

theorem changedValid_g267_i0 : Valid changedWitness_g267_i0 := by decide
theorem changedSourceDelays_g267_i0 :
    delays (zeroNext changedSource_g267_i0) 0 = [0,1] := by decide
theorem changedTargetDelays_g267_i0 :
    delays (zeroNext changedTarget_g267_i0) 0 = [0] := by decide

theorem weightedTransfer_g267_i0 (B : Nat)
    (h : WeightedBound B changedSource_g267_i0) :
    WeightedBound B changedTarget_g267_i0 := by
  have hv : Valid changedWitness_g267_i0.reverse :=
    reverse_valid changedWitness_g267_i0 changedValid_g267_i0
  apply valid_weighted_bound changedWitness_g267_i0.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g267_i0) 0 := by
      simpa [changedTarget_g267_i0, changedWitness_g267_i0, Witness.reverse] using hd
    rw [changedTargetDelays_g267_i0] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext changedSource_g267_i0) 0 := by
      rw [changedSourceDelays_g267_i0]
      simp
    simpa [changedSource_g267_i0, changedWitness_g267_i0, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [changedSource_g267_i0, changedWitness_g267_i0, Witness.reverse] using h

/-- Exact root merge in group 313; the weighted dominator has delay 1. -/
def changedWitness_g313_i1 : Witness :=
  ⟨"1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---",
   "1RB---_0RC0RE_0RD0RA_1LD1LE_1RB1LF_0LE0LF",
   [2,1,21,13,10,8,11,12,17,14,21,0],
   [1,2,3,4,0,5],[5,2,3,4,1,0],false,false,1,1⟩

def changedSource_g313_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g313_i1.first)
def changedTarget_g313_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g313_i1.second)

theorem changedValid_g313_i1 : Valid changedWitness_g313_i1 := by decide
theorem changedSourceDelays_g313_i1 :
    delays (zeroNext changedSource_g313_i1) 0 = [0,1] := by decide
theorem changedTargetDelays_g313_i1 :
    delays (zeroNext changedTarget_g313_i1) 0 = [0] := by decide

theorem weightedTransfer_g313_i1 (B : Nat)
    (h : WeightedBound B changedSource_g313_i1) :
    WeightedBound B changedTarget_g313_i1 := by
  have hv : Valid changedWitness_g313_i1.reverse :=
    reverse_valid changedWitness_g313_i1 changedValid_g313_i1
  apply valid_weighted_bound changedWitness_g313_i1.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g313_i1) 0 := by
      simpa [changedTarget_g313_i1, changedWitness_g313_i1, Witness.reverse] using hd
    rw [changedTargetDelays_g313_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext changedSource_g313_i1) 0 := by
      rw [changedSourceDelays_g313_i1]
      simp
    simpa [changedSource_g313_i1, changedWitness_g313_i1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [changedSource_g313_i1, changedWitness_g313_i1, Witness.reverse] using h

/-- Exact root merge in group 322; the weighted dominator has delay 2. -/
def changedWitness_g322_i1 : Witness :=
  ⟨"1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE",
   "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RD1LE",
   [2,9,10,13,23,6,24,0,24,22,15,1],
   [3,5,2,4,0,1],[4,5,2,3,0,1],false,false,1,1⟩

def changedSource_g322_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g322_i1.first)
def changedTarget_g322_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g322_i1.second)

theorem changedValid_g322_i1 : Valid changedWitness_g322_i1 := by decide
theorem changedSourceDelays_g322_i1 :
    delays (zeroNext changedSource_g322_i1) 0 = [0,1,2] := by decide
theorem changedTargetDelays_g322_i1 :
    delays (zeroNext changedTarget_g322_i1) 0 = [0] := by decide

theorem weightedTransfer_g322_i1 (B : Nat)
    (h : WeightedBound B changedSource_g322_i1) :
    WeightedBound B changedTarget_g322_i1 := by
  have hv : Valid changedWitness_g322_i1.reverse :=
    reverse_valid changedWitness_g322_i1 changedValid_g322_i1
  apply valid_weighted_bound changedWitness_g322_i1.reverse hv B 0 2
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g322_i1) 0 := by
      simpa [changedTarget_g322_i1, changedWitness_g322_i1, Witness.reverse] using hd
    rw [changedTargetDelays_g322_i1] at hd'
    simp at hd'
    omega
  · have hmem : 2 ∈ delays (zeroNext changedSource_g322_i1) 0 := by
      rw [changedSourceDelays_g322_i1]
      simp
    simpa [changedSource_g322_i1, changedWitness_g322_i1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 2
    omega
  · simpa [changedSource_g322_i1, changedWitness_g322_i1, Witness.reverse] using h

/-- Exact root merge in group 491; the weighted dominator has delay 1. -/
def changedWitness_g491_i1 : Witness :=
  ⟨"1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---",
   "1RB---_1LC0RD_0LD0LC_1RE0LF_0RF0RA_1RB0RC",
   [2,1,21,4,10,11,24,7,24,0,13,8],
   [3,5,0,1,2,4],[4,5,0,1,2,3],false,false,1,1⟩

def changedSource_g491_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g491_i1.first)
def changedTarget_g491_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal changedWitness_g491_i1.second)

theorem changedValid_g491_i1 : Valid changedWitness_g491_i1 := by decide
theorem changedSourceDelays_g491_i1 :
    delays (zeroNext changedSource_g491_i1) 0 = [0,1] := by decide
theorem changedTargetDelays_g491_i1 :
    delays (zeroNext changedTarget_g491_i1) 0 = [0] := by decide

theorem weightedTransfer_g491_i1 (B : Nat)
    (h : WeightedBound B changedSource_g491_i1) :
    WeightedBound B changedTarget_g491_i1 := by
  have hv : Valid changedWitness_g491_i1.reverse :=
    reverse_valid changedWitness_g491_i1 changedValid_g491_i1
  apply valid_weighted_bound changedWitness_g491_i1.reverse hv B 0 1
  · intro d hd
    have hd' : d ∈ delays (zeroNext changedTarget_g491_i1) 0 := by
      simpa [changedTarget_g491_i1, changedWitness_g491_i1, Witness.reverse] using hd
    rw [changedTargetDelays_g491_i1] at hd'
    simp at hd'
    omega
  · have hmem : 1 ∈ delays (zeroNext changedSource_g491_i1) 0 := by
      rw [changedSourceDelays_g491_i1]
      simp
    simpa [changedSource_g491_i1, changedWitness_g491_i1, Witness.reverse] using hmem
  · change 1 + 0 ≤ 1 + 1
    omega
  · simpa [changedSource_g491_i1, changedWitness_g491_i1, Witness.reverse] using h

theorem allChangedDominatorTransfers (B : Nat)
    (h_g31_i16 : WeightedBound B changedSource_g31_i16)
    (h_g49_i0 : WeightedBound B changedSource_g49_i0)
    (h_g70_i4 : WeightedBound B changedSource_g70_i4)
    (h_g70_i11 : WeightedBound B changedSource_g70_i11)
    (h_g118_i0 : WeightedBound B changedSource_g118_i0)
    (h_g177_i5 : WeightedBound B changedSource_g177_i5)
    (h_g267_i0 : WeightedBound B changedSource_g267_i0)
    (h_g313_i1 : WeightedBound B changedSource_g313_i1)
    (h_g322_i1 : WeightedBound B changedSource_g322_i1)
    (h_g491_i1 : WeightedBound B changedSource_g491_i1)
    :
    WeightedBound B changedTarget_g31_i16 ∧
    WeightedBound B changedTarget_g49_i0 ∧
    WeightedBound B changedTarget_g70_i4 ∧
    WeightedBound B changedTarget_g70_i11 ∧
    WeightedBound B changedTarget_g118_i0 ∧
    WeightedBound B changedTarget_g177_i5 ∧
    WeightedBound B changedTarget_g267_i0 ∧
    WeightedBound B changedTarget_g313_i1 ∧
    WeightedBound B changedTarget_g322_i1 ∧
    WeightedBound B changedTarget_g491_i1 := by
  exact ⟨weightedTransfer_g31_i16 B h_g31_i16,
    weightedTransfer_g49_i0 B h_g49_i0,
    weightedTransfer_g70_i4 B h_g70_i4,
    weightedTransfer_g70_i11 B h_g70_i11,
    weightedTransfer_g118_i0 B h_g118_i0,
    weightedTransfer_g177_i5 B h_g177_i5,
    weightedTransfer_g267_i0 B h_g267_i0,
    weightedTransfer_g313_i1 B h_g313_i1,
    weightedTransfer_g322_i1 B h_g322_i1,
    weightedTransfer_g491_i1 B h_g491_i1⟩

namespace Group31
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g31_i16) :
    WeightedBound B changedTarget_g31_i16 :=
  weightedTransfer_g31_i16 B h
end Group31

namespace Group49
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g49_i0) :
    WeightedBound B changedTarget_g49_i0 :=
  weightedTransfer_g49_i0 B h
end Group49

namespace Group70A
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g70_i4) :
    WeightedBound B changedTarget_g70_i4 :=
  weightedTransfer_g70_i4 B h
end Group70A

namespace Group70B
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g70_i11) :
    WeightedBound B changedTarget_g70_i11 :=
  weightedTransfer_g70_i11 B h
end Group70B

namespace Group118
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g118_i0) :
    WeightedBound B changedTarget_g118_i0 :=
  weightedTransfer_g118_i0 B h
end Group118

namespace Group177
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g177_i5) :
    WeightedBound B changedTarget_g177_i5 :=
  weightedTransfer_g177_i5 B h
end Group177

namespace Group267
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g267_i0) :
    WeightedBound B changedTarget_g267_i0 :=
  weightedTransfer_g267_i0 B h
end Group267

namespace Group313
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g313_i1) :
    WeightedBound B changedTarget_g313_i1 :=
  weightedTransfer_g313_i1 B h
end Group313

namespace Group322
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g322_i1) :
    WeightedBound B changedTarget_g322_i1 :=
  weightedTransfer_g322_i1 B h
end Group322

namespace Group491
 theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B changedSource_g491_i1) :
    WeightedBound B changedTarget_g491_i1 :=
  weightedTransfer_g491_i1 B h
end Group491

#print axioms weightedTransfer_g31_i16
#print axioms weightedTransfer_g49_i0
#print axioms weightedTransfer_g70_i4
#print axioms weightedTransfer_g70_i11
#print axioms weightedTransfer_g118_i0
#print axioms weightedTransfer_g177_i5
#print axioms weightedTransfer_g267_i0
#print axioms weightedTransfer_g313_i1
#print axioms weightedTransfer_g322_i1
#print axioms weightedTransfer_g491_i1
#print axioms Group31.WeightedTransfer
#print axioms Group49.WeightedTransfer
#print axioms Group70A.WeightedTransfer
#print axioms Group70B.WeightedTransfer
#print axioms Group118.WeightedTransfer
#print axioms Group177.WeightedTransfer
#print axioms Group267.WeightedTransfer
#print axioms Group313.WeightedTransfer
#print axioms Group322.WeightedTransfer
#print axioms Group491.WeightedTransfer
#print axioms allChangedDominatorTransfers

end BB6.RosterMerge
