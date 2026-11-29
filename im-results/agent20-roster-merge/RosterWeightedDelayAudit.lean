import RosterWeighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6Coverage

/-- Maximum of the exact source-defined incoming blank-delay set. -/
def rootMaxDelay (m : BB6Coverage.Machine) : Nat :=
  (delays (zeroNext m) 0).foldl Nat.max 0

def m_g6_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---")

theorem delaySet_g6_i0 :
    delays (zeroNext m_g6_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g6_i0 : rootMaxDelay m_g6_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g6_i0]

def m_g6_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RC---")

theorem delaySet_g6_i4 :
    delays (zeroNext m_g6_i4) 0 = [0] := by decide

theorem maxDelay_g6_i4 : rootMaxDelay m_g6_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g6_i4]

def m_g6_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LA---")

theorem delaySet_g6_i3 :
    delays (zeroNext m_g6_i3) 0 = [0,1,2] := by decide

theorem maxDelay_g6_i3 : rootMaxDelay m_g6_i3 = 2 := by
  simp [rootMaxDelay, delaySet_g6_i3]

def m_g6_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RC---")

theorem delaySet_g6_i5 :
    delays (zeroNext m_g6_i5) 0 = [0] := by decide

theorem maxDelay_g6_i5 : rootMaxDelay m_g6_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g6_i5]

def m_g7_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---")

theorem delaySet_g7_i1 :
    delays (zeroNext m_g7_i1) 0 = [0] := by decide

theorem maxDelay_g7_i1 : rootMaxDelay m_g7_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g7_i1]

def m_g7_i16 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0RE---")

theorem delaySet_g7_i16 :
    delays (zeroNext m_g7_i16) 0 = [0,1,2,3] := by decide

theorem maxDelay_g7_i16 : rootMaxDelay m_g7_i16 = 3 := by
  simp [rootMaxDelay, delaySet_g7_i16]

def m_g7_i9 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LA---")

theorem delaySet_g7_i9 :
    delays (zeroNext m_g7_i9) 0 = [0,1] := by decide

theorem maxDelay_g7_i9 : rootMaxDelay m_g7_i9 = 1 := by
  simp [rootMaxDelay, delaySet_g7_i9]

def m_g7_i13 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0RB---")

theorem delaySet_g7_i13 :
    delays (zeroNext m_g7_i13) 0 = [0,1,2] := by decide

theorem maxDelay_g7_i13 : rootMaxDelay m_g7_i13 = 2 := by
  simp [rootMaxDelay, delaySet_g7_i13]

def m_g7_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LB---")

theorem delaySet_g7_i3 :
    delays (zeroNext m_g7_i3) 0 = [0] := by decide

theorem maxDelay_g7_i3 : rootMaxDelay m_g7_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g7_i3]

def m_g7_i10 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RC---")

theorem delaySet_g7_i10 :
    delays (zeroNext m_g7_i10) 0 = [0,1,2] := by decide

theorem maxDelay_g7_i10 : rootMaxDelay m_g7_i10 = 2 := by
  simp [rootMaxDelay, delaySet_g7_i10]

def m_g7_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RC---")

theorem delaySet_g7_i4 :
    delays (zeroNext m_g7_i4) 0 = [0,1,2] := by decide

theorem maxDelay_g7_i4 : rootMaxDelay m_g7_i4 = 2 := by
  simp [rootMaxDelay, delaySet_g7_i4]

def m_g7_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---")

theorem delaySet_g7_i5 :
    delays (zeroNext m_g7_i5) 0 = [0] := by decide

theorem maxDelay_g7_i5 : rootMaxDelay m_g7_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g7_i5]

def m_g7_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0RB---")

theorem delaySet_g7_i6 :
    delays (zeroNext m_g7_i6) 0 = [0,1,2] := by decide

theorem maxDelay_g7_i6 : rootMaxDelay m_g7_i6 = 2 := by
  simp [rootMaxDelay, delaySet_g7_i6]

def m_g7_i14 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LA---")

theorem delaySet_g7_i14 :
    delays (zeroNext m_g7_i14) 0 = [0,1] := by decide

theorem maxDelay_g7_i14 : rootMaxDelay m_g7_i14 = 1 := by
  simp [rootMaxDelay, delaySet_g7_i14]

def m_g7_i8 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LD---")

theorem delaySet_g7_i8 :
    delays (zeroNext m_g7_i8) 0 = [0] := by decide

theorem maxDelay_g7_i8 : rootMaxDelay m_g7_i8 = 0 := by
  simp [rootMaxDelay, delaySet_g7_i8]

def m_g7_i18 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0RE---")

theorem delaySet_g7_i18 :
    delays (zeroNext m_g7_i18) 0 = [0,1,2,3] := by decide

theorem maxDelay_g7_i18 : rootMaxDelay m_g7_i18 = 3 := by
  simp [rootMaxDelay, delaySet_g7_i18]

def m_g9_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---")

theorem delaySet_g9_i0 :
    delays (zeroNext m_g9_i0) 0 = [0] := by decide

theorem maxDelay_g9_i0 : rootMaxDelay m_g9_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g9_i0]

def m_g9_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1LC0RA_1RD0LB_1RE0LD_1RA1RF_0RB---")

theorem delaySet_g9_i1 :
    delays (zeroNext m_g9_i1) 0 = [0] := by decide

theorem maxDelay_g9_i1 : rootMaxDelay m_g9_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g9_i1]

def m_g12_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD")

theorem delaySet_g12_i0 :
    delays (zeroNext m_g12_i0) 0 = [0] := by decide

theorem maxDelay_g12_i0 : rootMaxDelay m_g12_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g12_i0]

def m_g12_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_0LA0RC_1RD0RF_1LE1RB_1RF0LE_0RA---")

theorem delaySet_g12_i1 :
    delays (zeroNext m_g12_i1) 0 = [0,1] := by decide

theorem maxDelay_g12_i1 : rootMaxDelay m_g12_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g12_i1]

def m_g12_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1LC1RF_1RD0LC_0RE---_1RF0LA_0LE0RA")

theorem delaySet_g12_i2 :
    delays (zeroNext m_g12_i2) 0 = [0] := by decide

theorem maxDelay_g12_i2 : rootMaxDelay m_g12_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g12_i2]

def m_g13_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RE_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---")

theorem delaySet_g13_i2 :
    delays (zeroNext m_g13_i2) 0 = [0] := by decide

theorem maxDelay_g13_i2 : rootMaxDelay m_g13_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g13_i2]

def m_g13_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB0RA_1LD---")

theorem delaySet_g13_i3 :
    delays (zeroNext m_g13_i3) 0 = [0] := by decide

theorem maxDelay_g13_i3 : rootMaxDelay m_g13_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g13_i3]

def m_g20_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB")

theorem delaySet_g20_i0 :
    delays (zeroNext m_g20_i0) 0 = [0] := by decide

theorem maxDelay_g20_i0 : rootMaxDelay m_g20_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g20_i0]

def m_g20_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_1RC0LA_1LD1RA_1RB1LE_0LF1LD_---0LB")

theorem delaySet_g20_i1 :
    delays (zeroNext m_g20_i1) 0 = [0] := by decide

theorem maxDelay_g20_i1 : rootMaxDelay m_g20_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g20_i1]

def m_g23_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB")

theorem delaySet_g23_i0 :
    delays (zeroNext m_g23_i0) 0 = [0] := by decide

theorem maxDelay_g23_i0 : rootMaxDelay m_g23_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g23_i0]

def m_g23_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1LC0LC_1RE0RA_0LB---_1LF0RC_1LD1LE")

theorem delaySet_g23_i1 :
    delays (zeroNext m_g23_i1) 0 = [0] := by decide

theorem maxDelay_g23_i1 : rootMaxDelay m_g23_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g23_i1]

def m_g23_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1RC1RA_0RD---_1RE0RE_1LA0LF_1LD1RC")

theorem delaySet_g23_i2 :
    delays (zeroNext m_g23_i2) 0 = [0] := by decide

theorem maxDelay_g23_i2 : rootMaxDelay m_g23_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g23_i2]

def m_g28_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA")

theorem delaySet_g28_i0 :
    delays (zeroNext m_g28_i0) 0 = [0] := by decide

theorem maxDelay_g28_i0 : rootMaxDelay m_g28_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g28_i0]

def m_g28_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1RC1LB_1RD1RF_1RE0RE_1LB1RD_1RA0LF")

theorem delaySet_g28_i1 :
    delays (zeroNext m_g28_i1) 0 = [0] := by decide

theorem maxDelay_g28_i1 : rootMaxDelay m_g28_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g28_i1]

def m_g31_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---")

theorem delaySet_g31_i0 :
    delays (zeroNext m_g31_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g31_i0 : rootMaxDelay m_g31_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g31_i0]

def m_g31_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RB---")

theorem delaySet_g31_i3 :
    delays (zeroNext m_g31_i3) 0 = [0] := by decide

theorem maxDelay_g31_i3 : rootMaxDelay m_g31_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i3]

def m_g31_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_0LC0RE_0RE0LD_1LA1LB_1RF---_1LC0RB")

theorem delaySet_g31_i1 :
    delays (zeroNext m_g31_i1) 0 = [0] := by decide

theorem maxDelay_g31_i1 : rootMaxDelay m_g31_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i1]

def m_g31_i19 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RC_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA")

theorem delaySet_g31_i19 :
    delays (zeroNext m_g31_i19) 0 = [0] := by decide

theorem maxDelay_g31_i19 : rootMaxDelay m_g31_i19 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i19]

def m_g31_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LE_0LC0RF_1RB---")

theorem delaySet_g31_i2 :
    delays (zeroNext m_g31_i2) 0 = [0,1,2] := by decide

theorem maxDelay_g31_i2 : rootMaxDelay m_g31_i2 = 2 := by
  simp [rootMaxDelay, delaySet_g31_i2]

def m_g31_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_1LA---")

theorem delaySet_g31_i6 :
    delays (zeroNext m_g31_i6) 0 = [0] := by decide

theorem maxDelay_g31_i6 : rootMaxDelay m_g31_i6 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i6]

def m_g31_i24 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RE0LD_1LE1LF_1RB0LF_0LC0RA")

theorem delaySet_g31_i24 :
    delays (zeroNext m_g31_i24) 0 = [0] := by decide

theorem maxDelay_g31_i24 : rootMaxDelay m_g31_i24 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i24]

def m_g31_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---")

theorem delaySet_g31_i5 :
    delays (zeroNext m_g31_i5) 0 = [0] := by decide

theorem maxDelay_g31_i5 : rootMaxDelay m_g31_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i5]

def m_g31_i18 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RF_0LC---")

theorem delaySet_g31_i18 :
    delays (zeroNext m_g31_i18) 0 = [0,1,2] := by decide

theorem maxDelay_g31_i18 : rootMaxDelay m_g31_i18 = 2 := by
  simp [rootMaxDelay, delaySet_g31_i18]

def m_g31_i16 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RF0LD_1LA1LE_0LC0RF_1RB---")

theorem delaySet_g31_i16 :
    delays (zeroNext m_g31_i16) 0 = [0] := by decide

theorem maxDelay_g31_i16 : rootMaxDelay m_g31_i16 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i16]

def m_g31_i17 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RA0LD_1LE1LF_1RB0LF_0LC0RA")

theorem delaySet_g31_i17 :
    delays (zeroNext m_g31_i17) 0 = [0,1,2] := by decide

theorem maxDelay_g31_i17 : rootMaxDelay m_g31_i17 = 2 := by
  simp [rootMaxDelay, delaySet_g31_i17]

def m_g31_i10 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LE_0LC0RF_0LC---")

theorem delaySet_g31_i10 :
    delays (zeroNext m_g31_i10) 0 = [0,1,2] := by decide

theorem maxDelay_g31_i10 : rootMaxDelay m_g31_i10 = 2 := by
  simp [rootMaxDelay, delaySet_g31_i10]

def m_g31_i23 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_0RB---")

theorem delaySet_g31_i23 :
    delays (zeroNext m_g31_i23) 0 = [0] := by decide

theorem maxDelay_g31_i23 : rootMaxDelay m_g31_i23 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i23]

def m_g31_i11 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LE_0LC1RF_0LB---")

theorem delaySet_g31_i11 :
    delays (zeroNext m_g31_i11) 0 = [0,1,2] := by decide

theorem maxDelay_g31_i11 : rootMaxDelay m_g31_i11 = 2 := by
  simp [rootMaxDelay, delaySet_g31_i11]

def m_g31_i15 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RD_0RA---")

theorem delaySet_g31_i15 :
    delays (zeroNext m_g31_i15) 0 = [0,1] := by decide

theorem maxDelay_g31_i15 : rootMaxDelay m_g31_i15 = 1 := by
  simp [rootMaxDelay, delaySet_g31_i15]

def m_g31_i20 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LC---")

theorem delaySet_g31_i20 :
    delays (zeroNext m_g31_i20) 0 = [0,1,2] := by decide

theorem maxDelay_g31_i20 : rootMaxDelay m_g31_i20 = 2 := by
  simp [rootMaxDelay, delaySet_g31_i20]

def m_g31_i21 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RB---")

theorem delaySet_g31_i21 :
    delays (zeroNext m_g31_i21) 0 = [0] := by decide

theorem maxDelay_g31_i21 : rootMaxDelay m_g31_i21 = 0 := by
  simp [rootMaxDelay, delaySet_g31_i21]

def m_g32_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---")

theorem delaySet_g32_i0 :
    delays (zeroNext m_g32_i0) 0 = [0] := by decide

theorem maxDelay_g32_i0 : rootMaxDelay m_g32_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g32_i0]

def m_g32_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC0LE_1LA1RB_0LA0LB_0RE1RF_0RA---")

theorem delaySet_g32_i1 :
    delays (zeroNext m_g32_i1) 0 = [0,1] := by decide

theorem maxDelay_g32_i1 : rootMaxDelay m_g32_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g32_i1]

def m_g35_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---")

theorem delaySet_g35_i0 :
    delays (zeroNext m_g35_i0) 0 = [0] := by decide

theorem maxDelay_g35_i0 : rootMaxDelay m_g35_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g35_i0]

def m_g35_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RA_1RD0LC_0RE1RB_0LB1RF_0RB0LB")

theorem delaySet_g35_i1 :
    delays (zeroNext m_g35_i1) 0 = [0] := by decide

theorem maxDelay_g35_i1 : rootMaxDelay m_g35_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g35_i1]

def m_g37_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA")

theorem delaySet_g37_i0 :
    delays (zeroNext m_g37_i0) 0 = [0] := by decide

theorem maxDelay_g37_i0 : rootMaxDelay m_g37_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g37_i0]

def m_g37_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC0RA_1RA0LD_0LE1LC_0RC0LC_1RB---")

theorem delaySet_g37_i3 :
    delays (zeroNext m_g37_i3) 0 = [0] := by decide

theorem maxDelay_g37_i3 : rootMaxDelay m_g37_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g37_i3]

def m_g38_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---")

theorem delaySet_g38_i0 :
    delays (zeroNext m_g38_i0) 0 = [0,1] := by decide

theorem maxDelay_g38_i0 : rootMaxDelay m_g38_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g38_i0]

def m_g38_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0RC---_1LD0RF_0LE0RC_1RC1LF_0LA1LB")

theorem delaySet_g38_i1 :
    delays (zeroNext m_g38_i1) 0 = [0,1] := by decide

theorem maxDelay_g38_i1 : rootMaxDelay m_g38_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g38_i1]

def m_g38_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0RC0LA_1LA1RD_0RF1RE_0LA---_1LE0RB")

theorem delaySet_g38_i2 :
    delays (zeroNext m_g38_i2) 0 = [0,1] := by decide

theorem maxDelay_g38_i2 : rootMaxDelay m_g38_i2 = 1 := by
  simp [rootMaxDelay, delaySet_g38_i2]

def m_g39_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE")

theorem delaySet_g39_i0 :
    delays (zeroNext m_g39_i0) 0 = [0,1] := by decide

theorem maxDelay_g39_i0 : rootMaxDelay m_g39_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g39_i0]

def m_g39_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0LC0RE_1LE1LD_1LB0LB_1RF0RC_---0RA")

theorem delaySet_g39_i1 :
    delays (zeroNext m_g39_i1) 0 = [0] := by decide

theorem maxDelay_g39_i1 : rootMaxDelay m_g39_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g39_i1]

def m_g40_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---")

theorem delaySet_g40_i0 :
    delays (zeroNext m_g40_i0) 0 = [0] := by decide

theorem maxDelay_g40_i0 : rootMaxDelay m_g40_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g40_i0]

def m_g40_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1RC0RE_1LD0RF_1LA1LD_0RA1RA_1RE---")

theorem delaySet_g40_i1 :
    delays (zeroNext m_g40_i1) 0 = [0,1] := by decide

theorem maxDelay_g40_i1 : rootMaxDelay m_g40_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g40_i1]

def m_g46_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---")

theorem delaySet_g46_i0 :
    delays (zeroNext m_g46_i0) 0 = [0,1] := by decide

theorem maxDelay_g46_i0 : rootMaxDelay m_g46_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g46_i0]

def m_g46_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD0RA")

theorem delaySet_g46_i1 :
    delays (zeroNext m_g46_i1) 0 = [0] := by decide

theorem maxDelay_g46_i1 : rootMaxDelay m_g46_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g46_i1]

def m_g49_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA")

theorem delaySet_g49_i0 :
    delays (zeroNext m_g49_i0) 0 = [0] := by decide

theorem maxDelay_g49_i0 : rootMaxDelay m_g49_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g49_i0]

def m_g49_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_0LA0RC_0RD0RE_1LC1RD_1LE1LF_1LB---")

theorem delaySet_g49_i1 :
    delays (zeroNext m_g49_i1) 0 = [0,1] := by decide

theorem maxDelay_g49_i1 : rootMaxDelay m_g49_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g49_i1]

def m_g52_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF")

theorem delaySet_g52_i0 :
    delays (zeroNext m_g52_i0) 0 = [0] := by decide

theorem maxDelay_g52_i0 : rootMaxDelay m_g52_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g52_i0]

def m_g52_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC0LB_1LE0RD_1LE0RA_1RF0LD_1RC0RF")

theorem delaySet_g52_i1 :
    delays (zeroNext m_g52_i1) 0 = [0] := by decide

theorem maxDelay_g52_i1 : rootMaxDelay m_g52_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g52_i1]

def m_g52_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_1LC0RD_1LA0LC_1RB0LE_1LF---_0RA0RF")

theorem delaySet_g52_i2 :
    delays (zeroNext m_g52_i2) 0 = [0,1] := by decide

theorem maxDelay_g52_i2 : rootMaxDelay m_g52_i2 = 1 := by
  simp [rootMaxDelay, delaySet_g52_i2]

def m_g52_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RA_1LD0LC_1RB0LA_1LF---_0RD0RF")

theorem delaySet_g52_i3 :
    delays (zeroNext m_g52_i3) 0 = [0] := by decide

theorem maxDelay_g52_i3 : rootMaxDelay m_g52_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g52_i3]

def m_g55_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE")

theorem delaySet_g55_i0 :
    delays (zeroNext m_g55_i0) 0 = [0] := by decide

theorem maxDelay_g55_i0 : rootMaxDelay m_g55_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g55_i0]

def m_g55_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_1RC0RB_1RD1RF_1LA0LD_1RB0LD_---0RA")

theorem delaySet_g55_i1 :
    delays (zeroNext m_g55_i1) 0 = [0] := by decide

theorem maxDelay_g55_i1 : rootMaxDelay m_g55_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g55_i1]

def m_g59_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD")

theorem delaySet_g59_i0 :
    delays (zeroNext m_g59_i0) 0 = [0] := by decide

theorem maxDelay_g59_i0 : rootMaxDelay m_g59_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g59_i0]

def m_g59_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RD_1RC0RF_0LD0RE_1RF0LC_1LC---_1RA0LB")

theorem delaySet_g59_i1 :
    delays (zeroNext m_g59_i1) 0 = [0] := by decide

theorem maxDelay_g59_i1 : rootMaxDelay m_g59_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g59_i1]

def m_g61_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE")

theorem delaySet_g61_i0 :
    delays (zeroNext m_g61_i0) 0 = [0] := by decide

theorem maxDelay_g61_i0 : rootMaxDelay m_g61_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g61_i0]

def m_g61_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_1LC0RE_1LF1LD_1RB0LC_1LB1RA_---0LA")

theorem delaySet_g61_i2 :
    delays (zeroNext m_g61_i2) 0 = [0] := by decide

theorem maxDelay_g61_i2 : rootMaxDelay m_g61_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g61_i2]

def m_g62_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---")

theorem delaySet_g62_i0 :
    delays (zeroNext m_g62_i0) 0 = [0,1] := by decide

theorem maxDelay_g62_i0 : rootMaxDelay m_g62_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g62_i0]

def m_g62_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC1RB_1LA1LE_0LC0LA_1LF0RE_1LC---")

theorem delaySet_g62_i1 :
    delays (zeroNext m_g62_i1) 0 = [0] := by decide

theorem maxDelay_g62_i1 : rootMaxDelay m_g62_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g62_i1]

def m_g66_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA")

theorem delaySet_g66_i0 :
    delays (zeroNext m_g66_i0) 0 = [0] := by decide

theorem maxDelay_g66_i0 : rootMaxDelay m_g66_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g66_i0]

def m_g66_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RC---")

theorem delaySet_g66_i1 :
    delays (zeroNext m_g66_i1) 0 = [0,1] := by decide

theorem maxDelay_g66_i1 : rootMaxDelay m_g66_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g66_i1]

def m_g68_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF")

theorem delaySet_g68_i0 :
    delays (zeroNext m_g68_i0) 0 = [0] := by decide

theorem maxDelay_g68_i0 : rootMaxDelay m_g68_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g68_i0]

def m_g68_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_1RC1RE_1LD0RE_0LF1RE_1RB0RC_---1LA")

theorem delaySet_g68_i1 :
    delays (zeroNext m_g68_i1) 0 = [0] := by decide

theorem maxDelay_g68_i1 : rootMaxDelay m_g68_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g68_i1]

def m_g70_i27 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_0LC0RE_0RE0LD_1LA1LE_1RF---_1LC0RB")

theorem delaySet_g70_i27 :
    delays (zeroNext m_g70_i27) 0 = [0] := by decide

theorem maxDelay_g70_i27 : rootMaxDelay m_g70_i27 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i27]

def m_g70_i31 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RD_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA")

theorem delaySet_g70_i31 :
    delays (zeroNext m_g70_i31) 0 = [0] := by decide

theorem maxDelay_g70_i31 : rootMaxDelay m_g70_i31 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i31]

def m_g70_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RA")

theorem delaySet_g70_i1 :
    delays (zeroNext m_g70_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i1 : rootMaxDelay m_g70_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i1]

def m_g70_i10 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RF0LD_1LA1LF_0LC0RF_1RB---")

theorem delaySet_g70_i10 :
    delays (zeroNext m_g70_i10) 0 = [0] := by decide

theorem maxDelay_g70_i10 : rootMaxDelay m_g70_i10 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i10]

def m_g70_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---")

theorem delaySet_g70_i2 :
    delays (zeroNext m_g70_i2) 0 = [0] := by decide

theorem maxDelay_g70_i2 : rootMaxDelay m_g70_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i2]

def m_g70_i34 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_1RC---")

theorem delaySet_g70_i34 :
    delays (zeroNext m_g70_i34) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i34 : rootMaxDelay m_g70_i34 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i34]

def m_g70_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LE_1RD0LF_1LB0RF_1LC0LA_0LB0RC")

theorem delaySet_g70_i5 :
    delays (zeroNext m_g70_i5) 0 = [0] := by decide

theorem maxDelay_g70_i5 : rootMaxDelay m_g70_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i5]

def m_g70_i42 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---")

theorem delaySet_g70_i42 :
    delays (zeroNext m_g70_i42) 0 = [0] := by decide

theorem maxDelay_g70_i42 : rootMaxDelay m_g70_i42 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i42]

def m_g70_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RF_1RB---")

theorem delaySet_g70_i3 :
    delays (zeroNext m_g70_i3) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i3 : rootMaxDelay m_g70_i3 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i3]

def m_g70_i28 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RE0LD_1LE1LA_1RB0LF_0LC0RA")

theorem delaySet_g70_i28 :
    delays (zeroNext m_g70_i28) 0 = [0] := by decide

theorem maxDelay_g70_i28 : rootMaxDelay m_g70_i28 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i28]

def m_g70_i30 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_1LA---")

theorem delaySet_g70_i30 :
    delays (zeroNext m_g70_i30) 0 = [0] := by decide

theorem maxDelay_g70_i30 : rootMaxDelay m_g70_i30 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i30]

def m_g70_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RF0LD_1LA1LF_0LC0RA_1RB---")

theorem delaySet_g70_i4 :
    delays (zeroNext m_g70_i4) 0 = [0] := by decide

theorem maxDelay_g70_i4 : rootMaxDelay m_g70_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i4]

def m_g70_i21 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RE")

theorem delaySet_g70_i21 :
    delays (zeroNext m_g70_i21) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i21 : rootMaxDelay m_g70_i21 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i21]

def m_g70_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RE0LD_1LE1LA_1RB0LF_0LC0RE")

theorem delaySet_g70_i6 :
    delays (zeroNext m_g70_i6) 0 = [0] := by decide

theorem maxDelay_g70_i6 : rootMaxDelay m_g70_i6 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i6]

def m_g70_i26 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LA---")

theorem delaySet_g70_i26 :
    delays (zeroNext m_g70_i26) 0 = [0] := by decide

theorem maxDelay_g70_i26 : rootMaxDelay m_g70_i26 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i26]

def m_g70_i50 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1RB---")

theorem delaySet_g70_i50 :
    delays (zeroNext m_g70_i50) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i50 : rootMaxDelay m_g70_i50 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i50]

def m_g70_i7 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1RE---")

theorem delaySet_g70_i7 :
    delays (zeroNext m_g70_i7) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i7 : rootMaxDelay m_g70_i7 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i7]

def m_g70_i8 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---")

theorem delaySet_g70_i8 :
    delays (zeroNext m_g70_i8) 0 = [0] := by decide

theorem maxDelay_g70_i8 : rootMaxDelay m_g70_i8 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i8]

def m_g70_i13 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LD---")

theorem delaySet_g70_i13 :
    delays (zeroNext m_g70_i13) 0 = [0] := by decide

theorem maxDelay_g70_i13 : rootMaxDelay m_g70_i13 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i13]

def m_g70_i47 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC0RB_0RE0LD_1LE1LA_1RF0LB_1LC0RB")

theorem delaySet_g70_i47 :
    delays (zeroNext m_g70_i47) 0 = [0] := by decide

theorem maxDelay_g70_i47 : rootMaxDelay m_g70_i47 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i47]

def m_g70_i48 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_0LC0RB_0RE0LD_1LA1LE_1RF---_1LC0RB")

theorem delaySet_g70_i48 :
    delays (zeroNext m_g70_i48) 0 = [0] := by decide

theorem maxDelay_g70_i48 : rootMaxDelay m_g70_i48 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i48]

def m_g70_i49 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1LC0RC_0RD0LC_0LE0RA_1LF---_1RD0LC")

theorem delaySet_g70_i49 :
    delays (zeroNext m_g70_i49) 0 = [0] := by decide

theorem maxDelay_g70_i49 : rootMaxDelay m_g70_i49 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i49]

def m_g70_i11 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RF0LD_1LA1LF_0LC0RE_1RB---")

theorem delaySet_g70_i11 :
    delays (zeroNext m_g70_i11) 0 = [0] := by decide

theorem maxDelay_g70_i11 : rootMaxDelay m_g70_i11 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i11]

def m_g70_i37 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RF")

theorem delaySet_g70_i37 :
    delays (zeroNext m_g70_i37) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i37 : rootMaxDelay m_g70_i37 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i37]

def m_g70_i12 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RD---")

theorem delaySet_g70_i12 :
    delays (zeroNext m_g70_i12) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i12 : rootMaxDelay m_g70_i12 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i12]

def m_g70_i20 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LE---")

theorem delaySet_g70_i20 :
    delays (zeroNext m_g70_i20) 0 = [0] := by decide

theorem maxDelay_g70_i20 : rootMaxDelay m_g70_i20 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i20]

def m_g70_i18 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---")

theorem delaySet_g70_i18 :
    delays (zeroNext m_g70_i18) 0 = [0] := by decide

theorem maxDelay_g70_i18 : rootMaxDelay m_g70_i18 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i18]

def m_g70_i22 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RD---")

theorem delaySet_g70_i22 :
    delays (zeroNext m_g70_i22) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i22 : rootMaxDelay m_g70_i22 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i22]

def m_g70_i25 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_1RC---")

theorem delaySet_g70_i25 :
    delays (zeroNext m_g70_i25) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i25 : rootMaxDelay m_g70_i25 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i25]

def m_g70_i43 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LB---")

theorem delaySet_g70_i43 :
    delays (zeroNext m_g70_i43) 0 = [0] := by decide

theorem maxDelay_g70_i43 : rootMaxDelay m_g70_i43 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i43]

def m_g70_i29 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LE_1RD0LF_1LB0RF_1LC0LA_0LB0RF")

theorem delaySet_g70_i29 :
    delays (zeroNext m_g70_i29) 0 = [0] := by decide

theorem maxDelay_g70_i29 : rootMaxDelay m_g70_i29 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i29]

def m_g70_i46 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LE---")

theorem delaySet_g70_i46 :
    delays (zeroNext m_g70_i46) 0 = [0] := by decide

theorem maxDelay_g70_i46 : rootMaxDelay m_g70_i46 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i46]

def m_g70_i32 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LD---")

theorem delaySet_g70_i32 :
    delays (zeroNext m_g70_i32) 0 = [0] := by decide

theorem maxDelay_g70_i32 : rootMaxDelay m_g70_i32 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i32]

def m_g70_i44 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC0RE_0RE0LD_1LE1LA_1RF0LB_1LC0RB")

theorem delaySet_g70_i44 :
    delays (zeroNext m_g70_i44) 0 = [0] := by decide

theorem maxDelay_g70_i44 : rootMaxDelay m_g70_i44 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i44]

def m_g70_i38 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LD---")

theorem delaySet_g70_i38 :
    delays (zeroNext m_g70_i38) 0 = [0] := by decide

theorem maxDelay_g70_i38 : rootMaxDelay m_g70_i38 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i38]

def m_g70_i51 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1RE---")

theorem delaySet_g70_i51 :
    delays (zeroNext m_g70_i51) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i51 : rootMaxDelay m_g70_i51 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i51]

def m_g70_i35 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RE0LD_1LE1LA_1RB0LF_0LC0RF")

theorem delaySet_g70_i35 :
    delays (zeroNext m_g70_i35) 0 = [0] := by decide

theorem maxDelay_g70_i35 : rootMaxDelay m_g70_i35 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i35]

def m_g70_i36 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LA---")

theorem delaySet_g70_i36 :
    delays (zeroNext m_g70_i36) 0 = [0] := by decide

theorem maxDelay_g70_i36 : rootMaxDelay m_g70_i36 = 0 := by
  simp [rootMaxDelay, delaySet_g70_i36]

def m_g70_i39 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1RB---")

theorem delaySet_g70_i39 :
    delays (zeroNext m_g70_i39) 0 = [0,1,2] := by decide

theorem maxDelay_g70_i39 : rootMaxDelay m_g70_i39 = 2 := by
  simp [rootMaxDelay, delaySet_g70_i39]

def m_g73_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---")

theorem delaySet_g73_i0 :
    delays (zeroNext m_g73_i0) 0 = [0,1] := by decide

theorem maxDelay_g73_i0 : rootMaxDelay m_g73_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g73_i0]

def m_g73_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_0LC0RF_1RD0LB_1RE0LA_1RA1RC_1LB---")

theorem delaySet_g73_i1 :
    delays (zeroNext m_g73_i1) 0 = [0] := by decide

theorem maxDelay_g73_i1 : rootMaxDelay m_g73_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g73_i1]

def m_g76_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE")

theorem delaySet_g76_i0 :
    delays (zeroNext m_g76_i0) 0 = [0] := by decide

theorem maxDelay_g76_i0 : rootMaxDelay m_g76_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g76_i0]

def m_g76_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1RC1LA_0LD0RE_1RF0LC_1LC---_1RA1RF")

theorem delaySet_g76_i1 :
    delays (zeroNext m_g76_i1) 0 = [0] := by decide

theorem maxDelay_g76_i1 : rootMaxDelay m_g76_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g76_i1]

def m_g88_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD")

theorem delaySet_g88_i0 :
    delays (zeroNext m_g88_i0) 0 = [0] := by decide

theorem maxDelay_g88_i0 : rootMaxDelay m_g88_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g88_i0]

def m_g88_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1RC1RF_1LD---_1LE1RA_0LF0LB_0LA0RC")

theorem delaySet_g88_i1 :
    delays (zeroNext m_g88_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g88_i1 : rootMaxDelay m_g88_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g88_i1]

def m_g89_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RE---")

theorem delaySet_g89_i1 :
    delays (zeroNext m_g89_i1) 0 = [0] := by decide

theorem maxDelay_g89_i1 : rootMaxDelay m_g89_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g89_i1]

def m_g89_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LF_1RF0LD_1LE0RB_0LB1LA_0RD0RF")

theorem delaySet_g89_i2 :
    delays (zeroNext m_g89_i2) 0 = [0] := by decide

theorem maxDelay_g89_i2 : rootMaxDelay m_g89_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g89_i2]

def m_g93_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA")

theorem delaySet_g93_i0 :
    delays (zeroNext m_g93_i0) 0 = [0] := by decide

theorem maxDelay_g93_i0 : rootMaxDelay m_g93_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g93_i0]

def m_g93_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1LA0LA_---0RB")

theorem delaySet_g93_i1 :
    delays (zeroNext m_g93_i1) 0 = [0] := by decide

theorem maxDelay_g93_i1 : rootMaxDelay m_g93_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g93_i1]

def m_g94_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---")

theorem delaySet_g94_i0 :
    delays (zeroNext m_g94_i0) 0 = [0,1] := by decide

theorem maxDelay_g94_i0 : rootMaxDelay m_g94_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g94_i0]

def m_g94_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_0RC0LD_1LD1RA_0LE0RF_1RB0LB_0RB---")

theorem delaySet_g94_i1 :
    delays (zeroNext m_g94_i1) 0 = [0] := by decide

theorem maxDelay_g94_i1 : rootMaxDelay m_g94_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g94_i1]

def m_g97_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---")

theorem delaySet_g97_i0 :
    delays (zeroNext m_g97_i0) 0 = [0] := by decide

theorem maxDelay_g97_i0 : rootMaxDelay m_g97_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g97_i0]

def m_g97_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RA_0RE0LD_0LB1LE_0LB1RF_1RC0RF")

theorem delaySet_g97_i1 :
    delays (zeroNext m_g97_i1) 0 = [0] := by decide

theorem maxDelay_g97_i1 : rootMaxDelay m_g97_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g97_i1]

def m_g98_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC")

theorem delaySet_g98_i0 :
    delays (zeroNext m_g98_i0) 0 = [0] := by decide

theorem maxDelay_g98_i0 : rootMaxDelay m_g98_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g98_i0]

def m_g98_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1RC0LD_1LB0RA_0RC0LE_1LD0LC_1RD---")

theorem delaySet_g98_i1 :
    delays (zeroNext m_g98_i1) 0 = [0] := by decide

theorem maxDelay_g98_i1 : rootMaxDelay m_g98_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g98_i1]

def m_g98_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_0LC0RA_1RE0LD_1LE1LF_1LC0RB_1LB---")

theorem delaySet_g98_i2 :
    delays (zeroNext m_g98_i2) 0 = [0] := by decide

theorem maxDelay_g98_i2 : rootMaxDelay m_g98_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g98_i2]

def m_g101_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE")

theorem delaySet_g101_i0 :
    delays (zeroNext m_g101_i0) 0 = [0] := by decide

theorem maxDelay_g101_i0 : rootMaxDelay m_g101_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g101_i0]

def m_g101_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RA_1LD0LC_0RE0LA_0RD1LF_1RB---")

theorem delaySet_g101_i1 :
    delays (zeroNext m_g101_i1) 0 = [0] := by decide

theorem maxDelay_g101_i1 : rootMaxDelay m_g101_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g101_i1]

def m_g106_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---")

theorem delaySet_g106_i0 :
    delays (zeroNext m_g106_i0) 0 = [0,1] := by decide

theorem maxDelay_g106_i0 : rootMaxDelay m_g106_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g106_i0]

def m_g106_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_0RC1LA_1LD0RD_1LB0RA_1RF0LE_1RA---")

theorem delaySet_g106_i1 :
    delays (zeroNext m_g106_i1) 0 = [0] := by decide

theorem maxDelay_g106_i1 : rootMaxDelay m_g106_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g106_i1]

def m_g106_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1RC1RF_0RD1LB_1LE0RE_1LC0RB_1RA0LF")

theorem delaySet_g106_i2 :
    delays (zeroNext m_g106_i2) 0 = [0] := by decide

theorem maxDelay_g106_i2 : rootMaxDelay m_g106_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g106_i2]

def m_g107_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE")

theorem delaySet_g107_i0 :
    delays (zeroNext m_g107_i0) 0 = [0] := by decide

theorem maxDelay_g107_i0 : rootMaxDelay m_g107_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g107_i0]

def m_g107_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_1RB1RA")

theorem delaySet_g107_i1 :
    delays (zeroNext m_g107_i1) 0 = [0] := by decide

theorem maxDelay_g107_i1 : rootMaxDelay m_g107_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g107_i1]

def m_g108_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE")

theorem delaySet_g108_i0 :
    delays (zeroNext m_g108_i0) 0 = [0,1] := by decide

theorem maxDelay_g108_i0 : rootMaxDelay m_g108_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g108_i0]

def m_g108_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RD_1LC0RA_---1LA_1LE0LB_1RB1LF_0LE0LD")

theorem delaySet_g108_i1 :
    delays (zeroNext m_g108_i1) 0 = [0] := by decide

theorem maxDelay_g108_i1 : rootMaxDelay m_g108_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g108_i1]

def m_g109_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA")

theorem delaySet_g109_i0 :
    delays (zeroNext m_g109_i0) 0 = [0] := by decide

theorem maxDelay_g109_i0 : rootMaxDelay m_g109_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g109_i0]

def m_g109_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_1RC1RF_1RD---_1RE0RE_1LA1RD_1RA0LF")

theorem delaySet_g109_i2 :
    delays (zeroNext m_g109_i2) 0 = [0] := by decide

theorem maxDelay_g109_i2 : rootMaxDelay m_g109_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g109_i2]

def m_g109_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA")

theorem delaySet_g109_i1 :
    delays (zeroNext m_g109_i1) 0 = [0] := by decide

theorem maxDelay_g109_i1 : rootMaxDelay m_g109_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g109_i1]

def m_g109_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_0RC1RF_1LD---_1RE0RE_1LA1RD_1RA0LF")

theorem delaySet_g109_i3 :
    delays (zeroNext m_g109_i3) 0 = [0] := by decide

theorem maxDelay_g109_i3 : rootMaxDelay m_g109_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g109_i3]

def m_g117_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF")

theorem delaySet_g117_i0 :
    delays (zeroNext m_g117_i0) 0 = [0] := by decide

theorem maxDelay_g117_i0 : rootMaxDelay m_g117_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g117_i0]

def m_g117_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_0RC0RF_1RD0RC_1LE0RB_0RA0LD_0LE---")

theorem delaySet_g117_i1 :
    delays (zeroNext m_g117_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g117_i1 : rootMaxDelay m_g117_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g117_i1]

def m_g118_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE")

theorem delaySet_g118_i0 :
    delays (zeroNext m_g118_i0) 0 = [0] := by decide

theorem maxDelay_g118_i0 : rootMaxDelay m_g118_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g118_i0]

def m_g118_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_0LC0RE_1LD1LB_1RB0LB_0RF---_0RA1RE")

theorem delaySet_g118_i1 :
    delays (zeroNext m_g118_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g118_i1 : rootMaxDelay m_g118_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g118_i1]

def m_g120_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---")

theorem delaySet_g120_i0 :
    delays (zeroNext m_g120_i0) 0 = [0,1] := by decide

theorem maxDelay_g120_i0 : rootMaxDelay m_g120_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g120_i0]

def m_g120_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_1RC0RD_1LD0LE_1RB0LC_1LA0RB_0LD---")

theorem delaySet_g120_i1 :
    delays (zeroNext m_g120_i1) 0 = [0] := by decide

theorem maxDelay_g120_i1 : rootMaxDelay m_g120_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g120_i1]

def m_g121_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---")

theorem delaySet_g121_i0 :
    delays (zeroNext m_g121_i0) 0 = [0,1] := by decide

theorem maxDelay_g121_i0 : rootMaxDelay m_g121_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g121_i0]

def m_g121_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1RC0LE_1RD1RF_1LB0LE_1LC1LD_0RB1RA")

theorem delaySet_g121_i1 :
    delays (zeroNext m_g121_i1) 0 = [0] := by decide

theorem maxDelay_g121_i1 : rootMaxDelay m_g121_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g121_i1]

def m_g125_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---")

theorem delaySet_g125_i0 :
    delays (zeroNext m_g125_i0) 0 = [0,1] := by decide

theorem maxDelay_g125_i0 : rootMaxDelay m_g125_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g125_i0]

def m_g125_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LB_0LD0RC_1RE1LA_1RF1LB_1LE1LC")

theorem delaySet_g125_i1 :
    delays (zeroNext m_g125_i1) 0 = [0] := by decide

theorem maxDelay_g125_i1 : rootMaxDelay m_g125_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g125_i1]

def m_g125_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RC_1LA1RE_0RD0LC_1LB1RF_1RC0RE_1LE---")

theorem delaySet_g125_i4 :
    delays (zeroNext m_g125_i4) 0 = [0] := by decide

theorem maxDelay_g125_i4 : rootMaxDelay m_g125_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g125_i4]

def m_g125_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RC_1LA1RE_0RD0LC_1LB0RF_1RC0RE_0RE---")

theorem delaySet_g125_i2 :
    delays (zeroNext m_g125_i2) 0 = [0] := by decide

theorem maxDelay_g125_i2 : rootMaxDelay m_g125_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g125_i2]

def m_g125_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_0LD---")

theorem delaySet_g125_i3 :
    delays (zeroNext m_g125_i3) 0 = [0,1] := by decide

theorem maxDelay_g125_i3 : rootMaxDelay m_g125_i3 = 1 := by
  simp [rootMaxDelay, delaySet_g125_i3]

def m_g127_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE")

theorem delaySet_g127_i0 :
    delays (zeroNext m_g127_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g127_i0 : rootMaxDelay m_g127_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g127_i0]

def m_g127_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1LC0RD_1LD1LB_0RE0RF_0RC0RA_---0LB")

theorem delaySet_g127_i1 :
    delays (zeroNext m_g127_i1) 0 = [0] := by decide

theorem maxDelay_g127_i1 : rootMaxDelay m_g127_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g127_i1]

def m_g128_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---")

theorem delaySet_g128_i0 :
    delays (zeroNext m_g128_i0) 0 = [0] := by decide

theorem maxDelay_g128_i0 : rootMaxDelay m_g128_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g128_i0]

def m_g128_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RE_1RD0LC_0LB0RF_1LD1RD_1RB1RA")

theorem delaySet_g128_i1 :
    delays (zeroNext m_g128_i1) 0 = [0] := by decide

theorem maxDelay_g128_i1 : rootMaxDelay m_g128_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g128_i1]

def m_g131_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_1LB1LC")

theorem delaySet_g131_i4 :
    delays (zeroNext m_g131_i4) 0 = [0] := by decide

theorem maxDelay_g131_i4 : rootMaxDelay m_g131_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g131_i4]

def m_g131_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RC_1RC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF")

theorem delaySet_g131_i5 :
    delays (zeroNext m_g131_i5) 0 = [0] := by decide

theorem maxDelay_g131_i5 : rootMaxDelay m_g131_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g131_i5]

def m_g138_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB")

theorem delaySet_g138_i0 :
    delays (zeroNext m_g138_i0) 0 = [0] := by decide

theorem maxDelay_g138_i0 : rootMaxDelay m_g138_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g138_i0]

def m_g138_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RB_1RC1RF_1LD0RA_1LA1LE_1RA0LD_1RE---")

theorem delaySet_g138_i1 :
    delays (zeroNext m_g138_i1) 0 = [0] := by decide

theorem maxDelay_g138_i1 : rootMaxDelay m_g138_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g138_i1]

def m_g139_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---")

theorem delaySet_g139_i0 :
    delays (zeroNext m_g139_i0) 0 = [0,1,2,3] := by decide

theorem maxDelay_g139_i0 : rootMaxDelay m_g139_i0 = 3 := by
  simp [rootMaxDelay, delaySet_g139_i0]

def m_g139_i29 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LD---")

theorem delaySet_g139_i29 :
    delays (zeroNext m_g139_i29) 0 = [0] := by decide

theorem maxDelay_g139_i29 : rootMaxDelay m_g139_i29 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i29]

def m_g139_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RA---")

theorem delaySet_g139_i1 :
    delays (zeroNext m_g139_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g139_i1 : rootMaxDelay m_g139_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g139_i1]

def m_g139_i13 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LC---")

theorem delaySet_g139_i13 :
    delays (zeroNext m_g139_i13) 0 = [0] := by decide

theorem maxDelay_g139_i13 : rootMaxDelay m_g139_i13 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i13]

def m_g139_i20 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LC---")

theorem delaySet_g139_i20 :
    delays (zeroNext m_g139_i20) 0 = [0] := by decide

theorem maxDelay_g139_i20 : rootMaxDelay m_g139_i20 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i20]

def m_g139_i30 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RA---")

theorem delaySet_g139_i30 :
    delays (zeroNext m_g139_i30) 0 = [0,1,2] := by decide

theorem maxDelay_g139_i30 : rootMaxDelay m_g139_i30 = 2 := by
  simp [rootMaxDelay, delaySet_g139_i30]

def m_g139_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---")

theorem delaySet_g139_i3 :
    delays (zeroNext m_g139_i3) 0 = [0] := by decide

theorem maxDelay_g139_i3 : rootMaxDelay m_g139_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i3]

def m_g139_i23 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1LC0RF_0RA1LD_0RD0LE_1LA---_0LC0RA")

theorem delaySet_g139_i23 :
    delays (zeroNext m_g139_i23) 0 = [0,1,2] := by decide

theorem maxDelay_g139_i23 : rootMaxDelay m_g139_i23 = 2 := by
  simp [rootMaxDelay, delaySet_g139_i23]

def m_g139_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1LC0RF_0RA1LD_0RD0LE_1LA---_0LC0RF")

theorem delaySet_g139_i4 :
    delays (zeroNext m_g139_i4) 0 = [0,1,2] := by decide

theorem maxDelay_g139_i4 : rootMaxDelay m_g139_i4 = 2 := by
  simp [rootMaxDelay, delaySet_g139_i4]

def m_g139_i10 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC1RE_1LA0RD_0RB0LD_0LE0RF_1RC---")

theorem delaySet_g139_i10 :
    delays (zeroNext m_g139_i10) 0 = [0] := by decide

theorem maxDelay_g139_i10 : rootMaxDelay m_g139_i10 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i10]

def m_g139_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1RA---")

theorem delaySet_g139_i5 :
    delays (zeroNext m_g139_i5) 0 = [0,1,2] := by decide

theorem maxDelay_g139_i5 : rootMaxDelay m_g139_i5 = 2 := by
  simp [rootMaxDelay, delaySet_g139_i5]

def m_g139_i31 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LC---")

theorem delaySet_g139_i31 :
    delays (zeroNext m_g139_i31) 0 = [0] := by decide

theorem maxDelay_g139_i31 : rootMaxDelay m_g139_i31 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i31]

def m_g139_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_0RE---")

theorem delaySet_g139_i6 :
    delays (zeroNext m_g139_i6) 0 = [0,1,2,3] := by decide

theorem maxDelay_g139_i6 : rootMaxDelay m_g139_i6 = 3 := by
  simp [rootMaxDelay, delaySet_g139_i6]

def m_g139_i7 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LD---")

theorem delaySet_g139_i7 :
    delays (zeroNext m_g139_i7) 0 = [0] := by decide

theorem maxDelay_g139_i7 : rootMaxDelay m_g139_i7 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i7]

def m_g139_i24 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LE_0LD1RB")

theorem delaySet_g139_i24 :
    delays (zeroNext m_g139_i24) 0 = [0] := by decide

theorem maxDelay_g139_i24 : rootMaxDelay m_g139_i24 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i24]

def m_g139_i26 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RD_1RF0LD_0RE0LD_0LB1RF_0LF0RA")

theorem delaySet_g139_i26 :
    delays (zeroNext m_g139_i26) 0 = [0] := by decide

theorem maxDelay_g139_i26 : rootMaxDelay m_g139_i26 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i26]

def m_g139_i9 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1RA---")

theorem delaySet_g139_i9 :
    delays (zeroNext m_g139_i9) 0 = [0,1,2] := by decide

theorem maxDelay_g139_i9 : rootMaxDelay m_g139_i9 = 2 := by
  simp [rootMaxDelay, delaySet_g139_i9]

def m_g139_i27 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LC---")

theorem delaySet_g139_i27 :
    delays (zeroNext m_g139_i27) 0 = [0] := by decide

theorem maxDelay_g139_i27 : rootMaxDelay m_g139_i27 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i27]

def m_g139_i14 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RD_1RF0LD_0RE0LB_0LB1RF_0LF0RA")

theorem delaySet_g139_i14 :
    delays (zeroNext m_g139_i14) 0 = [0] := by decide

theorem maxDelay_g139_i14 : rootMaxDelay m_g139_i14 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i14]

def m_g139_i21 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LD_0LD1RB")

theorem delaySet_g139_i21 :
    delays (zeroNext m_g139_i21) 0 = [0] := by decide

theorem maxDelay_g139_i21 : rootMaxDelay m_g139_i21 = 0 := by
  simp [rootMaxDelay, delaySet_g139_i21]

def m_g140_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---")

theorem delaySet_g140_i0 :
    delays (zeroNext m_g140_i0) 0 = [0] := by decide

theorem maxDelay_g140_i0 : rootMaxDelay m_g140_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g140_i0]

def m_g140_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RC_1LD0RB_1RC0LE_1LF1LE_1LC1LA")

theorem delaySet_g140_i1 :
    delays (zeroNext m_g140_i1) 0 = [0] := by decide

theorem maxDelay_g140_i1 : rootMaxDelay m_g140_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g140_i1]

def m_g141_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD")

theorem delaySet_g141_i0 :
    delays (zeroNext m_g141_i0) 0 = [0] := by decide

theorem maxDelay_g141_i0 : rootMaxDelay m_g141_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g141_i0]

def m_g141_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_1LC0RC_1RD1LA_1RB1RE_0LC1RF_---1RA")

theorem delaySet_g141_i1 :
    delays (zeroNext m_g141_i1) 0 = [0] := by decide

theorem maxDelay_g141_i1 : rootMaxDelay m_g141_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g141_i1]

def m_g142_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB")

theorem delaySet_g142_i0 :
    delays (zeroNext m_g142_i0) 0 = [0] := by decide

theorem maxDelay_g142_i0 : rootMaxDelay m_g142_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g142_i0]

def m_g142_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RA_0LC0RC_1RE1LD_1LC1LF_---1RF_1RA0LD")

theorem delaySet_g142_i1 :
    delays (zeroNext m_g142_i1) 0 = [0] := by decide

theorem maxDelay_g142_i1 : rootMaxDelay m_g142_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g142_i1]

def m_g146_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA")

theorem delaySet_g146_i0 :
    delays (zeroNext m_g146_i0) 0 = [0] := by decide

theorem maxDelay_g146_i0 : rootMaxDelay m_g146_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g146_i0]

def m_g146_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_0RC1LF_0RD0LE_1LD0LA_1RB0LE_---1LE")

theorem delaySet_g146_i2 :
    delays (zeroNext m_g146_i2) 0 = [0] := by decide

theorem maxDelay_g146_i2 : rootMaxDelay m_g146_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g146_i2]

def m_g146_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF")

theorem delaySet_g146_i1 :
    delays (zeroNext m_g146_i1) 0 = [0] := by decide

theorem maxDelay_g146_i1 : rootMaxDelay m_g146_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g146_i1]

def m_g146_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_0RC1LF_0RD0LE_1LD0LE_1RB1LF_---1LA")

theorem delaySet_g146_i4 :
    delays (zeroNext m_g146_i4) 0 = [0] := by decide

theorem maxDelay_g146_i4 : rootMaxDelay m_g146_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g146_i4]

def m_g146_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_0RC1LF_0RD1LC_1LD0LE_1RB1LF_---1LA")

theorem delaySet_g146_i3 :
    delays (zeroNext m_g146_i3) 0 = [0] := by decide

theorem maxDelay_g146_i3 : rootMaxDelay m_g146_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g146_i3]

def m_g146_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0RC1LE_0RD1LC_1LD0LA_---1LF_1RB0LF")

theorem delaySet_g146_i5 :
    delays (zeroNext m_g146_i5) 0 = [0] := by decide

theorem maxDelay_g146_i5 : rootMaxDelay m_g146_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g146_i5]

def m_g150_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---")

theorem delaySet_g150_i0 :
    delays (zeroNext m_g150_i0) 0 = [0,1] := by decide

theorem maxDelay_g150_i0 : rootMaxDelay m_g150_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g150_i0]

def m_g150_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0LC0RF_1RD0LB_1RE0RB_1RA0RC_1LB---")

theorem delaySet_g150_i1 :
    delays (zeroNext m_g150_i1) 0 = [0] := by decide

theorem maxDelay_g150_i1 : rootMaxDelay m_g150_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g150_i1]

def m_g167_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---")

theorem delaySet_g167_i0 :
    delays (zeroNext m_g167_i0) 0 = [0] := by decide

theorem maxDelay_g167_i0 : rootMaxDelay m_g167_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g167_i0]

def m_g167_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_0RB---")

theorem delaySet_g167_i1 :
    delays (zeroNext m_g167_i1) 0 = [0] := by decide

theorem maxDelay_g167_i1 : rootMaxDelay m_g167_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g167_i1]

def m_g173_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---")

theorem delaySet_g173_i0 :
    delays (zeroNext m_g173_i0) 0 = [0] := by decide

theorem maxDelay_g173_i0 : rootMaxDelay m_g173_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g173_i0]

def m_g173_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC0RF_1LA0LD_1LE0RC_1LB1LD_1RB1RF")

theorem delaySet_g173_i1 :
    delays (zeroNext m_g173_i1) 0 = [0] := by decide

theorem maxDelay_g173_i1 : rootMaxDelay m_g173_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g173_i1]

def m_g173_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_1RC1RA_0RD0LF_1RE0RA_1LC---_1LC1LF")

theorem delaySet_g173_i2 :
    delays (zeroNext m_g173_i2) 0 = [0] := by decide

theorem maxDelay_g173_i2 : rootMaxDelay m_g173_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g173_i2]

def m_g176_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE")

theorem delaySet_g176_i0 :
    delays (zeroNext m_g176_i0) 0 = [0] := by decide

theorem maxDelay_g176_i0 : rootMaxDelay m_g176_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g176_i0]

def m_g176_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1RC1LA_0LD0RE_1RF0LC_1LC---_1RA0RC")

theorem delaySet_g176_i1 :
    delays (zeroNext m_g176_i1) 0 = [0] := by decide

theorem maxDelay_g176_i1 : rootMaxDelay m_g176_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g176_i1]

def m_g177_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---")

theorem delaySet_g177_i0 :
    delays (zeroNext m_g177_i0) 0 = [0] := by decide

theorem maxDelay_g177_i0 : rootMaxDelay m_g177_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g177_i0]

def m_g177_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---")

theorem delaySet_g177_i1 :
    delays (zeroNext m_g177_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g177_i1 : rootMaxDelay m_g177_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g177_i1]

def m_g177_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC1RF_0LB---")

theorem delaySet_g177_i2 :
    delays (zeroNext m_g177_i2) 0 = [0,1,2] := by decide

theorem maxDelay_g177_i2 : rootMaxDelay m_g177_i2 = 2 := by
  simp [rootMaxDelay, delaySet_g177_i2]

def m_g177_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1LA_0RA---")

theorem delaySet_g177_i6 :
    delays (zeroNext m_g177_i6) 0 = [0,1] := by decide

theorem maxDelay_g177_i6 : rootMaxDelay m_g177_i6 = 1 := by
  simp [rootMaxDelay, delaySet_g177_i6]

def m_g177_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_1LA---")

theorem delaySet_g177_i4 :
    delays (zeroNext m_g177_i4) 0 = [0] := by decide

theorem maxDelay_g177_i4 : rootMaxDelay m_g177_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g177_i4]

def m_g177_i7 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_1RB---")

theorem delaySet_g177_i7 :
    delays (zeroNext m_g177_i7) 0 = [0,1,2] := by decide

theorem maxDelay_g177_i7 : rootMaxDelay m_g177_i7 = 2 := by
  simp [rootMaxDelay, delaySet_g177_i7]

def m_g177_i13 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RE0LD_1LE1RB_1RB0LF_0LC0RA")

theorem delaySet_g177_i13 :
    delays (zeroNext m_g177_i13) 0 = [0] := by decide

theorem maxDelay_g177_i13 : rootMaxDelay m_g177_i13 = 0 := by
  simp [rootMaxDelay, delaySet_g177_i13]

def m_g177_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RF0LD_1LA1RB_0LC0RF_1RB---")

theorem delaySet_g177_i5 :
    delays (zeroNext m_g177_i5) 0 = [0] := by decide

theorem maxDelay_g177_i5 : rootMaxDelay m_g177_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g177_i5]

def m_g177_i8 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_0RA0LD_1LE1RB_1RB0LF_0LC0RA")

theorem delaySet_g177_i8 :
    delays (zeroNext m_g177_i8) 0 = [0,1,2] := by decide

theorem maxDelay_g177_i8 : rootMaxDelay m_g177_i8 = 2 := by
  simp [rootMaxDelay, delaySet_g177_i8]

def m_g177_i10 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_1LC0RC_0RF0LD_1LE---_1RF0LC_0LD0RA")

theorem delaySet_g177_i10 :
    delays (zeroNext m_g177_i10) 0 = [0] := by decide

theorem maxDelay_g177_i10 : rootMaxDelay m_g177_i10 = 0 := by
  simp [rootMaxDelay, delaySet_g177_i10]

def m_g177_i15 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_0LC0RE_0RE0LD_1LA1RF_1RF---_1LC0RB")

theorem delaySet_g177_i15 :
    delays (zeroNext m_g177_i15) 0 = [0] := by decide

theorem maxDelay_g177_i15 : rootMaxDelay m_g177_i15 = 0 := by
  simp [rootMaxDelay, delaySet_g177_i15]

def m_g188_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RB---")

theorem delaySet_g188_i2 :
    delays (zeroNext m_g188_i2) 0 = [0] := by decide

theorem maxDelay_g188_i2 : rootMaxDelay m_g188_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g188_i2]

def m_g188_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0RB_1LD0RE_0LE1LA_1LF0LB_1RB0LC")

theorem delaySet_g188_i3 :
    delays (zeroNext m_g188_i3) 0 = [0] := by decide

theorem maxDelay_g188_i3 : rootMaxDelay m_g188_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g188_i3]

def m_g191_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---")

theorem delaySet_g191_i0 :
    delays (zeroNext m_g191_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g191_i0 : rootMaxDelay m_g191_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g191_i0]

def m_g191_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RC---")

theorem delaySet_g191_i1 :
    delays (zeroNext m_g191_i1) 0 = [0] := by decide

theorem maxDelay_g191_i1 : rootMaxDelay m_g191_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g191_i1]

def m_g191_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RD_1RE0LD_0RE0LD_0LB0RF_1RB1RA")

theorem delaySet_g191_i2 :
    delays (zeroNext m_g191_i2) 0 = [0] := by decide

theorem maxDelay_g191_i2 : rootMaxDelay m_g191_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g191_i2]

def m_g191_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RB---")

theorem delaySet_g191_i3 :
    delays (zeroNext m_g191_i3) 0 = [0] := by decide

theorem maxDelay_g191_i3 : rootMaxDelay m_g191_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g191_i3]

def m_g192_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---")

theorem delaySet_g192_i0 :
    delays (zeroNext m_g192_i0) 0 = [0,1,2,3] := by decide

theorem maxDelay_g192_i0 : rootMaxDelay m_g192_i0 = 3 := by
  simp [rootMaxDelay, delaySet_g192_i0]

def m_g192_i19 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RD---")

theorem delaySet_g192_i19 :
    delays (zeroNext m_g192_i19) 0 = [0] := by decide

theorem maxDelay_g192_i19 : rootMaxDelay m_g192_i19 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i19]

def m_g192_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LE---")

theorem delaySet_g192_i1 :
    delays (zeroNext m_g192_i1) 0 = [0] := by decide

theorem maxDelay_g192_i1 : rootMaxDelay m_g192_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i1]

def m_g192_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LA_1RF0LD_0LE0RC_0RC0LB_1LE0RD")

theorem delaySet_g192_i6 :
    delays (zeroNext m_g192_i6) 0 = [0] := by decide

theorem maxDelay_g192_i6 : rootMaxDelay m_g192_i6 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i6]

def m_g192_i17 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_1RD---")

theorem delaySet_g192_i17 :
    delays (zeroNext m_g192_i17) 0 = [0,1,2] := by decide

theorem maxDelay_g192_i17 : rootMaxDelay m_g192_i17 = 2 := by
  simp [rootMaxDelay, delaySet_g192_i17]

def m_g192_i11 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RD---")

theorem delaySet_g192_i11 :
    delays (zeroNext m_g192_i11) 0 = [0] := by decide

theorem maxDelay_g192_i11 : rootMaxDelay m_g192_i11 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i11]

def m_g192_i25 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LE---")

theorem delaySet_g192_i25 :
    delays (zeroNext m_g192_i25) 0 = [0,1,2,3] := by decide

theorem maxDelay_g192_i25 : rootMaxDelay m_g192_i25 = 3 := by
  simp [rootMaxDelay, delaySet_g192_i25]

def m_g192_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD")

theorem delaySet_g192_i3 :
    delays (zeroNext m_g192_i3) 0 = [0] := by decide

theorem maxDelay_g192_i3 : rootMaxDelay m_g192_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i3]

def m_g192_i15 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_1RD---")

theorem delaySet_g192_i15 :
    delays (zeroNext m_g192_i15) 0 = [0,1,2] := by decide

theorem maxDelay_g192_i15 : rootMaxDelay m_g192_i15 = 2 := by
  simp [rootMaxDelay, delaySet_g192_i15]

def m_g192_i24 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LE---")

theorem delaySet_g192_i24 :
    delays (zeroNext m_g192_i24) 0 = [0] := by decide

theorem maxDelay_g192_i24 : rootMaxDelay m_g192_i24 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i24]

def m_g192_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1LC0RE_1RF0LD_1LA1LF_0LC0RA_0LE---")

theorem delaySet_g192_i4 :
    delays (zeroNext m_g192_i4) 0 = [0] := by decide

theorem maxDelay_g192_i4 : rootMaxDelay m_g192_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i4]

def m_g192_i22 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB")

theorem delaySet_g192_i22 :
    delays (zeroNext m_g192_i22) 0 = [0,1,2] := by decide

theorem maxDelay_g192_i22 : rootMaxDelay m_g192_i22 = 2 := by
  simp [rootMaxDelay, delaySet_g192_i22]

def m_g192_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_1RF0LD_1LA1LF_0LC0RA_0LE---")

theorem delaySet_g192_i5 :
    delays (zeroNext m_g192_i5) 0 = [0] := by decide

theorem maxDelay_g192_i5 : rootMaxDelay m_g192_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i5]

def m_g192_i23 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_0LC---_0LA0RD_1RE0LC_1LA0RC_1LD1LB")

theorem delaySet_g192_i23 :
    delays (zeroNext m_g192_i23) 0 = [0,1,2] := by decide

theorem maxDelay_g192_i23 : rootMaxDelay m_g192_i23 = 2 := by
  simp [rootMaxDelay, delaySet_g192_i23]

def m_g192_i7 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0LA_1RE0LD_0RE0LD_0LB0RA_0RD---")

theorem delaySet_g192_i7 :
    delays (zeroNext m_g192_i7) 0 = [0] := by decide

theorem maxDelay_g192_i7 : rootMaxDelay m_g192_i7 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i7]

def m_g192_i16 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LE_0RE---")

theorem delaySet_g192_i16 :
    delays (zeroNext m_g192_i16) 0 = [0] := by decide

theorem maxDelay_g192_i16 : rootMaxDelay m_g192_i16 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i16]

def m_g192_i9 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LC_0RE---")

theorem delaySet_g192_i9 :
    delays (zeroNext m_g192_i9) 0 = [0] := by decide

theorem maxDelay_g192_i9 : rootMaxDelay m_g192_i9 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i9]

def m_g192_i20 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0LA_1RE0LD_0RE0LB_0LB0RA_0RD---")

theorem delaySet_g192_i20 :
    delays (zeroNext m_g192_i20) 0 = [0] := by decide

theorem maxDelay_g192_i20 : rootMaxDelay m_g192_i20 = 0 := by
  simp [rootMaxDelay, delaySet_g192_i20]

def m_g195_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---")

theorem delaySet_g195_i0 :
    delays (zeroNext m_g195_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g195_i0 : rootMaxDelay m_g195_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g195_i0]

def m_g195_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RD---")

theorem delaySet_g195_i3 :
    delays (zeroNext m_g195_i3) 0 = [0] := by decide

theorem maxDelay_g195_i3 : rootMaxDelay m_g195_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g195_i3]

def m_g195_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RD---")

theorem delaySet_g195_i1 :
    delays (zeroNext m_g195_i1) 0 = [0] := by decide

theorem maxDelay_g195_i1 : rootMaxDelay m_g195_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g195_i1]

def m_g195_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0LB_0LD0RF_1LE0RB_1RC0LB_1RD1RA")

theorem delaySet_g195_i2 :
    delays (zeroNext m_g195_i2) 0 = [0] := by decide

theorem maxDelay_g195_i2 : rootMaxDelay m_g195_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g195_i2]

def m_g200_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---")

theorem delaySet_g200_i0 :
    delays (zeroNext m_g200_i0) 0 = [0,1] := by decide

theorem maxDelay_g200_i0 : rootMaxDelay m_g200_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g200_i0]

def m_g200_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_0RC1RF_1RD0LE_1LC1RB_1LA1RB_0RD---")

theorem delaySet_g200_i3 :
    delays (zeroNext m_g200_i3) 0 = [0] := by decide

theorem maxDelay_g200_i3 : rootMaxDelay m_g200_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g200_i3]

def m_g200_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RE_0LC---_1RE1LD_0LE1LB_1LC0RF_1RA1LD")

theorem delaySet_g200_i1 :
    delays (zeroNext m_g200_i1) 0 = [0] := by decide

theorem maxDelay_g200_i1 : rootMaxDelay m_g200_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g200_i1]

def m_g200_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1RF0RB_0LA---")

theorem delaySet_g200_i2 :
    delays (zeroNext m_g200_i2) 0 = [0,1] := by decide

theorem maxDelay_g200_i2 : rootMaxDelay m_g200_i2 = 1 := by
  simp [rootMaxDelay, delaySet_g200_i2]

def m_g201_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB")

theorem delaySet_g201_i0 :
    delays (zeroNext m_g201_i0) 0 = [0,1] := by decide

theorem maxDelay_g201_i0 : rootMaxDelay m_g201_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g201_i0]

def m_g201_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC1RD_1LD0LC_1RE0LF_0RF0RD_1LC0RA")

theorem delaySet_g201_i1 :
    delays (zeroNext m_g201_i1) 0 = [0] := by decide

theorem maxDelay_g201_i1 : rootMaxDelay m_g201_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g201_i1]

def m_g203_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD")

theorem delaySet_g203_i0 :
    delays (zeroNext m_g203_i0) 0 = [0] := by decide

theorem maxDelay_g203_i0 : rootMaxDelay m_g203_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g203_i0]

def m_g203_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB")

theorem delaySet_g203_i2 :
    delays (zeroNext m_g203_i2) 0 = [0] := by decide

theorem maxDelay_g203_i2 : rootMaxDelay m_g203_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g203_i2]

def m_g203_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE")

theorem delaySet_g203_i1 :
    delays (zeroNext m_g203_i1) 0 = [0] := by decide

theorem maxDelay_g203_i1 : rootMaxDelay m_g203_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g203_i1]

def m_g203_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RE_1RC1RF_1LD1RA_1LB1LD_1RA1LB_---0LE")

theorem delaySet_g203_i3 :
    delays (zeroNext m_g203_i3) 0 = [0] := by decide

theorem maxDelay_g203_i3 : rootMaxDelay m_g203_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g203_i3]

def m_g204_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---")

theorem delaySet_g204_i0 :
    delays (zeroNext m_g204_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g204_i0 : rootMaxDelay m_g204_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g204_i0]

def m_g204_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RA---")

theorem delaySet_g204_i4 :
    delays (zeroNext m_g204_i4) 0 = [0,1] := by decide

theorem maxDelay_g204_i4 : rootMaxDelay m_g204_i4 = 1 := by
  simp [rootMaxDelay, delaySet_g204_i4]

def m_g204_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC1RF_0LB---")

theorem delaySet_g204_i2 :
    delays (zeroNext m_g204_i2) 0 = [0,1,2] := by decide

theorem maxDelay_g204_i2 : rootMaxDelay m_g204_i2 = 2 := by
  simp [rootMaxDelay, delaySet_g204_i2]

def m_g204_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RF_0RA---")

theorem delaySet_g204_i5 :
    delays (zeroNext m_g204_i5) 0 = [0,1] := by decide

theorem maxDelay_g204_i5 : rootMaxDelay m_g204_i5 = 1 := by
  simp [rootMaxDelay, delaySet_g204_i5]

def m_g204_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RA---")

theorem delaySet_g204_i3 :
    delays (zeroNext m_g204_i3) 0 = [0,1] := by decide

theorem maxDelay_g204_i3 : rootMaxDelay m_g204_i3 = 1 := by
  simp [rootMaxDelay, delaySet_g204_i3]

def m_g204_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LB---")

theorem delaySet_g204_i6 :
    delays (zeroNext m_g204_i6) 0 = [0,1,2] := by decide

theorem maxDelay_g204_i6 : rootMaxDelay m_g204_i6 = 2 := by
  simp [rootMaxDelay, delaySet_g204_i6]

def m_g205_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF")

theorem delaySet_g205_i0 :
    delays (zeroNext m_g205_i0) 0 = [0,1] := by decide

theorem maxDelay_g205_i0 : rootMaxDelay m_g205_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g205_i0]

def m_g205_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1RC---_0RD1LC_1LE0RE_1LF1RA_1RA0LA")

theorem delaySet_g205_i1 :
    delays (zeroNext m_g205_i1) 0 = [0] := by decide

theorem maxDelay_g205_i1 : rootMaxDelay m_g205_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g205_i1]

def m_g205_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE")

theorem delaySet_g205_i2 :
    delays (zeroNext m_g205_i2) 0 = [0] := by decide

theorem maxDelay_g205_i2 : rootMaxDelay m_g205_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g205_i2]

def m_g205_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_1LC0RC_1LD0RB_1LE---_0LF1RE_1RA0LA")

theorem delaySet_g205_i3 :
    delays (zeroNext m_g205_i3) 0 = [0] := by decide

theorem maxDelay_g205_i3 : rootMaxDelay m_g205_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g205_i3]

def m_g206_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA")

theorem delaySet_g206_i0 :
    delays (zeroNext m_g206_i0) 0 = [0,1] := by decide

theorem maxDelay_g206_i0 : rootMaxDelay m_g206_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g206_i0]

def m_g206_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1RC0LB_1LD---_0RE1LE_1RF1LA_1RA0RD")

theorem delaySet_g206_i1 :
    delays (zeroNext m_g206_i1) 0 = [0] := by decide

theorem maxDelay_g206_i1 : rootMaxDelay m_g206_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g206_i1]

def m_g211_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---")

theorem delaySet_g211_i0 :
    delays (zeroNext m_g211_i0) 0 = [0] := by decide

theorem maxDelay_g211_i0 : rootMaxDelay m_g211_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g211_i0]

def m_g211_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1RC0LF_1RD1RB_1RE0RA_1RF0RB_1LB1LE")

theorem delaySet_g211_i1 :
    delays (zeroNext m_g211_i1) 0 = [0] := by decide

theorem maxDelay_g211_i1 : rootMaxDelay m_g211_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g211_i1]

def m_g217_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB")

theorem delaySet_g217_i0 :
    delays (zeroNext m_g217_i0) 0 = [0] := by decide

theorem maxDelay_g217_i0 : rootMaxDelay m_g217_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g217_i0]

def m_g217_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_1LC0RE_---1LD_1LE0LA_1RB1RF_0LB0LC")

theorem delaySet_g217_i1 :
    delays (zeroNext m_g217_i1) 0 = [0] := by decide

theorem maxDelay_g217_i1 : rootMaxDelay m_g217_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g217_i1]

def m_g218_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---")

theorem delaySet_g218_i0 :
    delays (zeroNext m_g218_i0) 0 = [0] := by decide

theorem maxDelay_g218_i0 : rootMaxDelay m_g218_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g218_i0]

def m_g218_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RA_1LC0LB_1RE0LD_1LE0LF_1LA0RC_1LA---")

theorem delaySet_g218_i1 :
    delays (zeroNext m_g218_i1) 0 = [0] := by decide

theorem maxDelay_g218_i1 : rootMaxDelay m_g218_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g218_i1]

def m_g226_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD")

theorem delaySet_g226_i0 :
    delays (zeroNext m_g226_i0) 0 = [0] := by decide

theorem maxDelay_g226_i0 : rootMaxDelay m_g226_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g226_i0]

def m_g226_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---")

theorem delaySet_g226_i1 :
    delays (zeroNext m_g226_i1) 0 = [0] := by decide

theorem maxDelay_g226_i1 : rootMaxDelay m_g226_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g226_i1]

def m_g231_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---")

theorem delaySet_g231_i0 :
    delays (zeroNext m_g231_i0) 0 = [0] := by decide

theorem maxDelay_g231_i0 : rootMaxDelay m_g231_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g231_i0]

def m_g231_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0LE_1RD0LB_0RA1RC_0RC0LA_0RC---")

theorem delaySet_g231_i1 :
    delays (zeroNext m_g231_i1) 0 = [0,1] := by decide

theorem maxDelay_g231_i1 : rootMaxDelay m_g231_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g231_i1]

def m_g232_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF")

theorem delaySet_g232_i0 :
    delays (zeroNext m_g232_i0) 0 = [0,1] := by decide

theorem maxDelay_g232_i0 : rootMaxDelay m_g232_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g232_i0]

def m_g232_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RA_0RC0LD_1LD0RF_0LE0LC_1LB1LD_1RA---")

theorem delaySet_g232_i1 :
    delays (zeroNext m_g232_i1) 0 = [0] := by decide

theorem maxDelay_g232_i1 : rootMaxDelay m_g232_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g232_i1]

def m_g236_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC")

theorem delaySet_g236_i0 :
    delays (zeroNext m_g236_i0) 0 = [0] := by decide

theorem maxDelay_g236_i0 : rootMaxDelay m_g236_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g236_i0]

def m_g236_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0RD_---0RB")

theorem delaySet_g236_i3 :
    delays (zeroNext m_g236_i3) 0 = [0,1] := by decide

theorem maxDelay_g236_i3 : rootMaxDelay m_g236_i3 = 1 := by
  simp [rootMaxDelay, delaySet_g236_i3]

def m_g236_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB")

theorem delaySet_g236_i1 :
    delays (zeroNext m_g236_i1) 0 = [0] := by decide

theorem maxDelay_g236_i1 : rootMaxDelay m_g236_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g236_i1]

def m_g236_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1LD0RB_---0LC")

theorem delaySet_g236_i4 :
    delays (zeroNext m_g236_i4) 0 = [0] := by decide

theorem maxDelay_g236_i4 : rootMaxDelay m_g236_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g236_i4]

def m_g236_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0LA_---0RB")

theorem delaySet_g236_i2 :
    delays (zeroNext m_g236_i2) 0 = [0,1] := by decide

theorem maxDelay_g236_i2 : rootMaxDelay m_g236_i2 = 1 := by
  simp [rootMaxDelay, delaySet_g236_i2]

def m_g236_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC")

theorem delaySet_g236_i5 :
    delays (zeroNext m_g236_i5) 0 = [0] := by decide

theorem maxDelay_g236_i5 : rootMaxDelay m_g236_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g236_i5]

def m_g237_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---")

theorem delaySet_g237_i0 :
    delays (zeroNext m_g237_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g237_i0 : rootMaxDelay m_g237_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g237_i0]

def m_g237_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---")

theorem delaySet_g237_i1 :
    delays (zeroNext m_g237_i1) 0 = [0] := by decide

theorem maxDelay_g237_i1 : rootMaxDelay m_g237_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g237_i1]

def m_g238_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC")

theorem delaySet_g238_i0 :
    delays (zeroNext m_g238_i0) 0 = [0] := by decide

theorem maxDelay_g238_i0 : rootMaxDelay m_g238_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g238_i0]

def m_g238_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD")

theorem delaySet_g238_i3 :
    delays (zeroNext m_g238_i3) 0 = [0] := by decide

theorem maxDelay_g238_i3 : rootMaxDelay m_g238_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g238_i3]

def m_g238_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC")

theorem delaySet_g238_i1 :
    delays (zeroNext m_g238_i1) 0 = [0] := by decide

theorem maxDelay_g238_i1 : rootMaxDelay m_g238_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g238_i1]

def m_g238_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD")

theorem delaySet_g238_i2 :
    delays (zeroNext m_g238_i2) 0 = [0] := by decide

theorem maxDelay_g238_i2 : rootMaxDelay m_g238_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g238_i2]

def m_g246_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---")

theorem delaySet_g246_i0 :
    delays (zeroNext m_g246_i0) 0 = [0] := by decide

theorem maxDelay_g246_i0 : rootMaxDelay m_g246_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g246_i0]

def m_g246_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1RC1RB_1RD0RA_1RE1LC_0LA0RF_1LE---")

theorem delaySet_g246_i1 :
    delays (zeroNext m_g246_i1) 0 = [0,1] := by decide

theorem maxDelay_g246_i1 : rootMaxDelay m_g246_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g246_i1]

def m_g252_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---")

theorem delaySet_g252_i0 :
    delays (zeroNext m_g252_i0) 0 = [0,1] := by decide

theorem maxDelay_g252_i0 : rootMaxDelay m_g252_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g252_i0]

def m_g252_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RA_1RD0RE_1LE0RF_0LF0LE_1RB0LC")

theorem delaySet_g252_i1 :
    delays (zeroNext m_g252_i1) 0 = [0] := by decide

theorem maxDelay_g252_i1 : rootMaxDelay m_g252_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g252_i1]

def m_g255_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD")

theorem delaySet_g255_i0 :
    delays (zeroNext m_g255_i0) 0 = [0] := by decide

theorem maxDelay_g255_i0 : rootMaxDelay m_g255_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g255_i0]

def m_g255_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1RB---")

theorem delaySet_g255_i1 :
    delays (zeroNext m_g255_i1) 0 = [0] := by decide

theorem maxDelay_g255_i1 : rootMaxDelay m_g255_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g255_i1]

def m_g259_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD")

theorem delaySet_g259_i0 :
    delays (zeroNext m_g259_i0) 0 = [0] := by decide

theorem maxDelay_g259_i0 : rootMaxDelay m_g259_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g259_i0]

def m_g259_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1LC1RF_1LA0LD_1LE1LE_0RA0LC_1RA---")

theorem delaySet_g259_i1 :
    delays (zeroNext m_g259_i1) 0 = [0,1] := by decide

theorem maxDelay_g259_i1 : rootMaxDelay m_g259_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g259_i1]

def m_g260_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---")

theorem delaySet_g260_i0 :
    delays (zeroNext m_g260_i0) 0 = [0] := by decide

theorem maxDelay_g260_i0 : rootMaxDelay m_g260_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g260_i0]

def m_g260_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1LC1RF_1LE0LD_1LC0RE_1RD0RA_0RD---")

theorem delaySet_g260_i1 :
    delays (zeroNext m_g260_i1) 0 = [0] := by decide

theorem maxDelay_g260_i1 : rootMaxDelay m_g260_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g260_i1]

def m_g265_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD")

theorem delaySet_g265_i0 :
    delays (zeroNext m_g265_i0) 0 = [0,1] := by decide

theorem maxDelay_g265_i0 : rootMaxDelay m_g265_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i0]

def m_g265_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RE_1RD1RA_1LE0LF_0RD0LD_0RA0LD")

theorem delaySet_g265_i3 :
    delays (zeroNext m_g265_i3) 0 = [0,1] := by decide

theorem maxDelay_g265_i3 : rootMaxDelay m_g265_i3 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i3]

def m_g265_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---")

theorem delaySet_g265_i1 :
    delays (zeroNext m_g265_i1) 0 = [0] := by decide

theorem maxDelay_g265_i1 : rootMaxDelay m_g265_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g265_i1]

def m_g265_i9 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB1RB")

theorem delaySet_g265_i9 :
    delays (zeroNext m_g265_i9) 0 = [0] := by decide

theorem maxDelay_g265_i9 : rootMaxDelay m_g265_i9 = 0 := by
  simp [rootMaxDelay, delaySet_g265_i9]

def m_g265_i11 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RB_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---")

theorem delaySet_g265_i11 :
    delays (zeroNext m_g265_i11) 0 = [0,1] := by decide

theorem maxDelay_g265_i11 : rootMaxDelay m_g265_i11 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i11]

def m_g265_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---")

theorem delaySet_g265_i2 :
    delays (zeroNext m_g265_i2) 0 = [0] := by decide

theorem maxDelay_g265_i2 : rootMaxDelay m_g265_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g265_i2]

def m_g265_i12 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB0LE")

theorem delaySet_g265_i12 :
    delays (zeroNext m_g265_i12) 0 = [0] := by decide

theorem maxDelay_g265_i12 : rootMaxDelay m_g265_i12 = 0 := by
  simp [rootMaxDelay, delaySet_g265_i12]

def m_g265_i13 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---")

theorem delaySet_g265_i13 :
    delays (zeroNext m_g265_i13) 0 = [0,1] := by decide

theorem maxDelay_g265_i13 : rootMaxDelay m_g265_i13 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i13]

def m_g265_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RD---")

theorem delaySet_g265_i4 :
    delays (zeroNext m_g265_i4) 0 = [0,1] := by decide

theorem maxDelay_g265_i4 : rootMaxDelay m_g265_i4 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i4]

def m_g265_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC")

theorem delaySet_g265_i6 :
    delays (zeroNext m_g265_i6) 0 = [0,1] := by decide

theorem maxDelay_g265_i6 : rootMaxDelay m_g265_i6 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i6]

def m_g265_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1LE1RB")

theorem delaySet_g265_i5 :
    delays (zeroNext m_g265_i5) 0 = [0] := by decide

theorem maxDelay_g265_i5 : rootMaxDelay m_g265_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g265_i5]

def m_g265_i7 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---")

theorem delaySet_g265_i7 :
    delays (zeroNext m_g265_i7) 0 = [0,1] := by decide

theorem maxDelay_g265_i7 : rootMaxDelay m_g265_i7 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i7]

def m_g265_i14 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_0LC0RA_1RB1LD_0LE1LB_1LA1LF_1LD---")

theorem delaySet_g265_i14 :
    delays (zeroNext m_g265_i14) 0 = [0] := by decide

theorem maxDelay_g265_i14 : rootMaxDelay m_g265_i14 = 0 := by
  simp [rootMaxDelay, delaySet_g265_i14]

def m_g265_i8 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC")

theorem delaySet_g265_i8 :
    delays (zeroNext m_g265_i8) 0 = [0] := by decide

theorem maxDelay_g265_i8 : rootMaxDelay m_g265_i8 = 0 := by
  simp [rootMaxDelay, delaySet_g265_i8]

def m_g265_i10 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RA---")

theorem delaySet_g265_i10 :
    delays (zeroNext m_g265_i10) 0 = [0,1] := by decide

theorem maxDelay_g265_i10 : rootMaxDelay m_g265_i10 = 1 := by
  simp [rootMaxDelay, delaySet_g265_i10]

def m_g267_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC")

theorem delaySet_g267_i0 :
    delays (zeroNext m_g267_i0) 0 = [0] := by decide

theorem maxDelay_g267_i0 : rootMaxDelay m_g267_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g267_i0]

def m_g267_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0RC1RE_1RD1RF_1LA0LF_1RB---_0RA0LC")

theorem delaySet_g267_i1 :
    delays (zeroNext m_g267_i1) 0 = [0,1] := by decide

theorem maxDelay_g267_i1 : rootMaxDelay m_g267_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g267_i1]

def m_g271_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA")

theorem delaySet_g271_i0 :
    delays (zeroNext m_g271_i0) 0 = [0,1] := by decide

theorem maxDelay_g271_i0 : rootMaxDelay m_g271_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g271_i0]

def m_g271_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC0RA_0LE1LD_1LC---_1LA1LF_0LB0RE")

theorem delaySet_g271_i1 :
    delays (zeroNext m_g271_i1) 0 = [0] := by decide

theorem maxDelay_g271_i1 : rootMaxDelay m_g271_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g271_i1]

def m_g276_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---")

theorem delaySet_g276_i0 :
    delays (zeroNext m_g276_i0) 0 = [0] := by decide

theorem maxDelay_g276_i0 : rootMaxDelay m_g276_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g276_i0]

def m_g276_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_1RC0RF_1RD0RE_1LE1LC_1RA0LD_1RE---")

theorem delaySet_g276_i1 :
    delays (zeroNext m_g276_i1) 0 = [0] := by decide

theorem maxDelay_g276_i1 : rootMaxDelay m_g276_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g276_i1]

def m_g289_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---")

theorem delaySet_g289_i0 :
    delays (zeroNext m_g289_i0) 0 = [0] := by decide

theorem maxDelay_g289_i0 : rootMaxDelay m_g289_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g289_i0]

def m_g289_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_0RC---")

theorem delaySet_g289_i1 :
    delays (zeroNext m_g289_i1) 0 = [0] := by decide

theorem maxDelay_g289_i1 : rootMaxDelay m_g289_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g289_i1]

def m_g297_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---")

theorem delaySet_g297_i3 :
    delays (zeroNext m_g297_i3) 0 = [0] := by decide

theorem maxDelay_g297_i3 : rootMaxDelay m_g297_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g297_i3]

def m_g297_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RC_1LD0RD_0LE0LF_1RA0LB_1RB1LE")

theorem delaySet_g297_i4 :
    delays (zeroNext m_g297_i4) 0 = [0] := by decide

theorem maxDelay_g297_i4 : rootMaxDelay m_g297_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g297_i4]

def m_g297_i6 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---")

theorem delaySet_g297_i6 :
    delays (zeroNext m_g297_i6) 0 = [0] := by decide

theorem maxDelay_g297_i6 : rootMaxDelay m_g297_i6 = 0 := by
  simp [rootMaxDelay, delaySet_g297_i6]

def m_g297_i7 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RC_1LD0RD_0LE0LF_1RA1LD_1RB1LE")

theorem delaySet_g297_i7 :
    delays (zeroNext m_g297_i7) 0 = [0] := by decide

theorem maxDelay_g297_i7 : rootMaxDelay m_g297_i7 = 0 := by
  simp [rootMaxDelay, delaySet_g297_i7]

def m_g303_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC")

theorem delaySet_g303_i0 :
    delays (zeroNext m_g303_i0) 0 = [0] := by decide

theorem maxDelay_g303_i0 : rootMaxDelay m_g303_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g303_i0]

def m_g303_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_0RB1RA")

theorem delaySet_g303_i1 :
    delays (zeroNext m_g303_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g303_i1 : rootMaxDelay m_g303_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g303_i1]

def m_g313_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0RE_0RD0RA_1LD1LE_1RB1LF_0LE0LF")

theorem delaySet_g313_i1 :
    delays (zeroNext m_g313_i1) 0 = [0] := by decide

theorem maxDelay_g313_i1 : rootMaxDelay m_g313_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g313_i1]

def m_g313_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---")

theorem delaySet_g313_i2 :
    delays (zeroNext m_g313_i2) 0 = [0,1] := by decide

theorem maxDelay_g313_i2 : rootMaxDelay m_g313_i2 = 1 := by
  simp [rootMaxDelay, delaySet_g313_i2]

def m_g315_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---")

theorem delaySet_g315_i0 :
    delays (zeroNext m_g315_i0) 0 = [0] := by decide

theorem maxDelay_g315_i0 : rootMaxDelay m_g315_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g315_i0]

def m_g315_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RA")

theorem delaySet_g315_i3 :
    delays (zeroNext m_g315_i3) 0 = [0] := by decide

theorem maxDelay_g315_i3 : rootMaxDelay m_g315_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g315_i3]

def m_g315_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---")

theorem delaySet_g315_i1 :
    delays (zeroNext m_g315_i1) 0 = [0] := by decide

theorem maxDelay_g315_i1 : rootMaxDelay m_g315_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g315_i1]

def m_g315_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RE")

theorem delaySet_g315_i2 :
    delays (zeroNext m_g315_i2) 0 = [0] := by decide

theorem maxDelay_g315_i2 : rootMaxDelay m_g315_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g315_i2]

def m_g317_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC")

theorem delaySet_g317_i0 :
    delays (zeroNext m_g317_i0) 0 = [0] := by decide

theorem maxDelay_g317_i0 : rootMaxDelay m_g317_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g317_i0]

def m_g317_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_1LC1RE_1LD1LC_1RB0RF_1RD1RA_---0LC")

theorem delaySet_g317_i1 :
    delays (zeroNext m_g317_i1) 0 = [0] := by decide

theorem maxDelay_g317_i1 : rootMaxDelay m_g317_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g317_i1]

def m_g318_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---")

theorem delaySet_g318_i0 :
    delays (zeroNext m_g318_i0) 0 = [0] := by decide

theorem maxDelay_g318_i0 : rootMaxDelay m_g318_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g318_i0]

def m_g318_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1RC0LD_1LB0RE_1RB0LB_1RA1RE_1LD---")

theorem delaySet_g318_i1 :
    delays (zeroNext m_g318_i1) 0 = [0] := by decide

theorem maxDelay_g318_i1 : rootMaxDelay m_g318_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g318_i1]

def m_g320_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---")

theorem delaySet_g320_i0 :
    delays (zeroNext m_g320_i0) 0 = [0] := by decide

theorem maxDelay_g320_i0 : rootMaxDelay m_g320_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g320_i0]

def m_g320_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_1RE---")

theorem delaySet_g320_i1 :
    delays (zeroNext m_g320_i1) 0 = [0] := by decide

theorem maxDelay_g320_i1 : rootMaxDelay m_g320_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g320_i1]

def m_g322_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE")

theorem delaySet_g322_i0 :
    delays (zeroNext m_g322_i0) 0 = [0,1,2] := by decide

theorem maxDelay_g322_i0 : rootMaxDelay m_g322_i0 = 2 := by
  simp [rootMaxDelay, delaySet_g322_i0]

def m_g322_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RD1LE")

theorem delaySet_g322_i2 :
    delays (zeroNext m_g322_i2) 0 = [0] := by decide

theorem maxDelay_g322_i2 : rootMaxDelay m_g322_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g322_i2]

def m_g322_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RD1LE")

theorem delaySet_g322_i1 :
    delays (zeroNext m_g322_i1) 0 = [0] := by decide

theorem maxDelay_g322_i1 : rootMaxDelay m_g322_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g322_i1]

def m_g322_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE")

theorem delaySet_g322_i3 :
    delays (zeroNext m_g322_i3) 0 = [0,1,2] := by decide

theorem maxDelay_g322_i3 : rootMaxDelay m_g322_i3 = 2 := by
  simp [rootMaxDelay, delaySet_g322_i3]

def m_g326_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB")

theorem delaySet_g326_i0 :
    delays (zeroNext m_g326_i0) 0 = [0,1] := by decide

theorem maxDelay_g326_i0 : rootMaxDelay m_g326_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g326_i0]

def m_g326_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC0RA_1RB1LD_0LE---_1LB1LE_0LC0RB")

theorem delaySet_g326_i1 :
    delays (zeroNext m_g326_i1) 0 = [0] := by decide

theorem maxDelay_g326_i1 : rootMaxDelay m_g326_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g326_i1]

def m_g328_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA")

theorem delaySet_g328_i0 :
    delays (zeroNext m_g328_i0) 0 = [0] := by decide

theorem maxDelay_g328_i0 : rootMaxDelay m_g328_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g328_i0]

def m_g328_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1RC1RE_1LD---_1RF0LE_0RA1LD_1RA0LF")

theorem delaySet_g328_i1 :
    delays (zeroNext m_g328_i1) 0 = [0,1] := by decide

theorem maxDelay_g328_i1 : rootMaxDelay m_g328_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g328_i1]

def m_g328_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA")

theorem delaySet_g328_i2 :
    delays (zeroNext m_g328_i2) 0 = [0] := by decide

theorem maxDelay_g328_i2 : rootMaxDelay m_g328_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g328_i2]

def m_g328_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1RC1RD_1LB---_0RA1LE_1RF0LD_1RA0LF")

theorem delaySet_g328_i3 :
    delays (zeroNext m_g328_i3) 0 = [0,1] := by decide

theorem maxDelay_g328_i3 : rootMaxDelay m_g328_i3 = 1 := by
  simp [rootMaxDelay, delaySet_g328_i3]

def m_g333_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF")

theorem delaySet_g333_i2 :
    delays (zeroNext m_g333_i2) 0 = [0] := by decide

theorem maxDelay_g333_i2 : rootMaxDelay m_g333_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g333_i2]

def m_g333_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LB_1RC1LC_1LD1RE_---0LA_1RB0RF_1RA0LF")

theorem delaySet_g333_i3 :
    delays (zeroNext m_g333_i3) 0 = [0] := by decide

theorem maxDelay_g333_i3 : rootMaxDelay m_g333_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g333_i3]

def m_g344_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---")

theorem delaySet_g344_i0 :
    delays (zeroNext m_g344_i0) 0 = [0] := by decide

theorem maxDelay_g344_i0 : rootMaxDelay m_g344_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g344_i0]

def m_g344_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_1RC---")

theorem delaySet_g344_i1 :
    delays (zeroNext m_g344_i1) 0 = [0] := by decide

theorem maxDelay_g344_i1 : rootMaxDelay m_g344_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g344_i1]

def m_g354_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF")

theorem delaySet_g354_i0 :
    delays (zeroNext m_g354_i0) 0 = [0] := by decide

theorem maxDelay_g354_i0 : rootMaxDelay m_g354_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g354_i0]

def m_g354_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF")

theorem delaySet_g354_i3 :
    delays (zeroNext m_g354_i3) 0 = [0] := by decide

theorem maxDelay_g354_i3 : rootMaxDelay m_g354_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g354_i3]

def m_g354_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF")

theorem delaySet_g354_i4 :
    delays (zeroNext m_g354_i4) 0 = [0] := by decide

theorem maxDelay_g354_i4 : rootMaxDelay m_g354_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g354_i4]

def m_g354_i8 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_1RC0RF_1RD---_0LE1RB_0LA0RD_1LD1RF")

theorem delaySet_g354_i8 :
    delays (zeroNext m_g354_i8) 0 = [0,1,2] := by decide

theorem maxDelay_g354_i8 : rootMaxDelay m_g354_i8 = 2 := by
  simp [rootMaxDelay, delaySet_g354_i8]

def m_g356_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---")

theorem delaySet_g356_i0 :
    delays (zeroNext m_g356_i0) 0 = [0] := by decide

theorem maxDelay_g356_i0 : rootMaxDelay m_g356_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g356_i0]

def m_g356_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LC_1LA1RE_1RD1LD_0RB0LA_1RA1RF_0RA---")

theorem delaySet_g356_i1 :
    delays (zeroNext m_g356_i1) 0 = [0,1] := by decide

theorem maxDelay_g356_i1 : rootMaxDelay m_g356_i1 = 1 := by
  simp [rootMaxDelay, delaySet_g356_i1]

def m_g361_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---")

theorem delaySet_g361_i0 :
    delays (zeroNext m_g361_i0) 0 = [0,1] := by decide

theorem maxDelay_g361_i0 : rootMaxDelay m_g361_i0 = 1 := by
  simp [rootMaxDelay, delaySet_g361_i0]

def m_g361_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_1RC1RF_1RD0RA_1LE0RC_1RA0LD_0RD---")

theorem delaySet_g361_i1 :
    delays (zeroNext m_g361_i1) 0 = [0] := by decide

theorem maxDelay_g361_i1 : rootMaxDelay m_g361_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g361_i1]

def m_g363_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---")

theorem delaySet_g363_i0 :
    delays (zeroNext m_g363_i0) 0 = [0] := by decide

theorem maxDelay_g363_i0 : rootMaxDelay m_g363_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g363_i0]

def m_g363_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LB---")

theorem delaySet_g363_i1 :
    delays (zeroNext m_g363_i1) 0 = [0,1,2] := by decide

theorem maxDelay_g363_i1 : rootMaxDelay m_g363_i1 = 2 := by
  simp [rootMaxDelay, delaySet_g363_i1]

def m_g368_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB")

theorem delaySet_g368_i1 :
    delays (zeroNext m_g368_i1) 0 = [0] := by decide

theorem maxDelay_g368_i1 : rootMaxDelay m_g368_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g368_i1]

def m_g368_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LA_1RC1RA_1RD1RF_1LE---_1RA0LF_0RB1LE")

theorem delaySet_g368_i2 :
    delays (zeroNext m_g368_i2) 0 = [0] := by decide

theorem maxDelay_g368_i2 : rootMaxDelay m_g368_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g368_i2]

def m_g369_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---")

theorem delaySet_g369_i1 :
    delays (zeroNext m_g369_i1) 0 = [0] := by decide

theorem maxDelay_g369_i1 : rootMaxDelay m_g369_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g369_i1]

def m_g369_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB0RE_1LD---")

theorem delaySet_g369_i4 :
    delays (zeroNext m_g369_i4) 0 = [0] := by decide

theorem maxDelay_g369_i4 : rootMaxDelay m_g369_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g369_i4]

def m_g370_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC")

theorem delaySet_g370_i0 :
    delays (zeroNext m_g370_i0) 0 = [0] := by decide

theorem maxDelay_g370_i0 : rootMaxDelay m_g370_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g370_i0]

def m_g370_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RA_1LC0RA_1RE1LD_1LE0LD_1RF0LB_---1RE")

theorem delaySet_g370_i1 :
    delays (zeroNext m_g370_i1) 0 = [0] := by decide

theorem maxDelay_g370_i1 : rootMaxDelay m_g370_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g370_i1]

def m_g395_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---")

theorem delaySet_g395_i2 :
    delays (zeroNext m_g395_i2) 0 = [0] := by decide

theorem maxDelay_g395_i2 : rootMaxDelay m_g395_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g395_i2]

def m_g395_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_1RB1RA")

theorem delaySet_g395_i3 :
    delays (zeroNext m_g395_i3) 0 = [0] := by decide

theorem maxDelay_g395_i3 : rootMaxDelay m_g395_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g395_i3]

def m_g421_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF")

theorem delaySet_g421_i0 :
    delays (zeroNext m_g421_i0) 0 = [0] := by decide

theorem maxDelay_g421_i0 : rootMaxDelay m_g421_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g421_i0]

def m_g421_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_1RC---_1RD1RC_1LA0RA_0RB0LF_1RD1LF")

theorem delaySet_g421_i2 :
    delays (zeroNext m_g421_i2) 0 = [0] := by decide

theorem maxDelay_g421_i2 : rootMaxDelay m_g421_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g421_i2]

def m_g421_i4 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LA_1LC0RC_1RE0LD_0RE0LA_1RF---_1RB1RF")

theorem delaySet_g421_i4 :
    delays (zeroNext m_g421_i4) 0 = [0] := by decide

theorem maxDelay_g421_i4 : rootMaxDelay m_g421_i4 = 0 := by
  simp [rootMaxDelay, delaySet_g421_i4]

def m_g421_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF")

theorem delaySet_g421_i1 :
    delays (zeroNext m_g421_i1) 0 = [0] := by decide

theorem maxDelay_g421_i1 : rootMaxDelay m_g421_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g421_i1]

def m_g421_i5 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---")

theorem delaySet_g421_i5 :
    delays (zeroNext m_g421_i5) 0 = [0] := by decide

theorem maxDelay_g421_i5 : rootMaxDelay m_g421_i5 = 0 := by
  simp [rootMaxDelay, delaySet_g421_i5]

def m_g421_i3 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---")

theorem delaySet_g421_i3 :
    delays (zeroNext m_g421_i3) 0 = [0] := by decide

theorem maxDelay_g421_i3 : rootMaxDelay m_g421_i3 = 0 := by
  simp [rootMaxDelay, delaySet_g421_i3]

def m_g421_i7 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_0LC1LB_1RC1LD_1LA0RE_1LB0RF_0LD1RF")

theorem delaySet_g421_i7 :
    delays (zeroNext m_g421_i7) 0 = [0] := by decide

theorem maxDelay_g421_i7 : rootMaxDelay m_g421_i7 = 0 := by
  simp [rootMaxDelay, delaySet_g421_i7]

def m_g452_i0 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA")

theorem delaySet_g452_i0 :
    delays (zeroNext m_g452_i0) 0 = [0] := by decide

theorem maxDelay_g452_i0 : rootMaxDelay m_g452_i0 = 0 := by
  simp [rootMaxDelay, delaySet_g452_i0]

def m_g452_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LD_1RC0LF_1LA0RA_0RC0LE_1LA0LC_---1LB")

theorem delaySet_g452_i1 :
    delays (zeroNext m_g452_i1) 0 = [0] := by decide

theorem maxDelay_g452_i1 : rootMaxDelay m_g452_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g452_i1]

def m_g455_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RE0RA")

theorem delaySet_g455_i1 :
    delays (zeroNext m_g455_i1) 0 = [0] := by decide

theorem maxDelay_g455_i1 : rootMaxDelay m_g455_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g455_i1]

def m_g455_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1RC_1LC1LA_0RE1LD_1LA0LB_---1RF_1RA0RF")

theorem delaySet_g455_i2 :
    delays (zeroNext m_g455_i2) 0 = [0] := by decide

theorem maxDelay_g455_i2 : rootMaxDelay m_g455_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g455_i2]

def m_g462_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC")

theorem delaySet_g462_i1 :
    delays (zeroNext m_g462_i1) 0 = [0] := by decide

theorem maxDelay_g462_i1 : rootMaxDelay m_g462_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g462_i1]

def m_g462_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB1LF_1LC1RD_0LE1LA_1RB0RB_---1LD_1LA0LC")

theorem delaySet_g462_i2 :
    delays (zeroNext m_g462_i2) 0 = [0] := by decide

theorem maxDelay_g462_i2 : rootMaxDelay m_g462_i2 = 0 := by
  simp [rootMaxDelay, delaySet_g462_i2]

def m_g491_i1 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB---_1LC0RD_0LD0LC_1RE0LF_0RF0RA_1RB0RC")

theorem delaySet_g491_i1 :
    delays (zeroNext m_g491_i1) 0 = [0] := by decide

theorem maxDelay_g491_i1 : rootMaxDelay m_g491_i1 = 0 := by
  simp [rootMaxDelay, delaySet_g491_i1]

def m_g491_i2 : BB6Coverage.Machine :=
  toAgent8Machine (literal "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---")

theorem delaySet_g491_i2 :
    delays (zeroNext m_g491_i2) 0 = [0,1] := by decide

theorem maxDelay_g491_i2 : rootMaxDelay m_g491_i2 = 1 := by
  simp [rootMaxDelay, delaySet_g491_i2]

theorem weightedOffset_g6_i0 :
    (-5 : Int) + (rootMaxDelay m_g6_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g6_i4 : Int) := by
  rw [maxDelay_g6_i0, maxDelay_g6_i4]
  omega

theorem weightedOffset_g6_i3 :
    (-5 : Int) + (rootMaxDelay m_g6_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g6_i5 : Int) := by
  rw [maxDelay_g6_i3, maxDelay_g6_i5]
  omega

theorem weightedOffset_g7_i16 :
    (-5 : Int) + (rootMaxDelay m_g7_i16 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g7_i1 : Int) := by
  rw [maxDelay_g7_i16, maxDelay_g7_i1]
  omega

theorem weightedOffset_g7_i13 :
    (-5 : Int) + (rootMaxDelay m_g7_i13 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g7_i9 : Int) := by
  rw [maxDelay_g7_i13, maxDelay_g7_i9]
  omega

theorem weightedOffset_g7_i10 :
    (-5 : Int) + (rootMaxDelay m_g7_i10 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g7_i3 : Int) := by
  rw [maxDelay_g7_i10, maxDelay_g7_i3]
  omega

theorem weightedOffset_g7_i4 :
    (-5 : Int) + (rootMaxDelay m_g7_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g7_i5 : Int) := by
  rw [maxDelay_g7_i4, maxDelay_g7_i5]
  omega

theorem weightedOffset_g7_i6 :
    (-5 : Int) + (rootMaxDelay m_g7_i6 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g7_i14 : Int) := by
  rw [maxDelay_g7_i6, maxDelay_g7_i14]
  omega

theorem weightedOffset_g7_i18 :
    (-5 : Int) + (rootMaxDelay m_g7_i18 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g7_i8 : Int) := by
  rw [maxDelay_g7_i18, maxDelay_g7_i8]
  omega

theorem weightedOffset_g9_i1 :
    (-4 : Int) + (rootMaxDelay m_g9_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g9_i0 : Int) := by
  rw [maxDelay_g9_i1, maxDelay_g9_i0]
  omega

theorem weightedOffset_g12_i0 :
    (-4 : Int) + (rootMaxDelay m_g12_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g12_i1 : Int) := by
  rw [maxDelay_g12_i0, maxDelay_g12_i1]
  omega

theorem weightedOffset_g12_i2 :
    (-3 : Int) + (rootMaxDelay m_g12_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g12_i1 : Int) := by
  rw [maxDelay_g12_i2, maxDelay_g12_i1]
  omega

theorem weightedOffset_g13_i3 :
    (0 : Int) + (rootMaxDelay m_g13_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g13_i2 : Int) := by
  rw [maxDelay_g13_i3, maxDelay_g13_i2]
  omega

theorem weightedOffset_g20_i1 :
    (0 : Int) + (rootMaxDelay m_g20_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g20_i0 : Int) := by
  rw [maxDelay_g20_i1, maxDelay_g20_i0]
  omega

theorem weightedOffset_g23_i0 :
    (-3 : Int) + (rootMaxDelay m_g23_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g23_i1 : Int) := by
  rw [maxDelay_g23_i0, maxDelay_g23_i1]
  omega

theorem weightedOffset_g23_i2 :
    (-1883 : Int) + (rootMaxDelay m_g23_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g23_i1 : Int) := by
  rw [maxDelay_g23_i2, maxDelay_g23_i1]
  omega

theorem weightedOffset_g28_i1 :
    (-19 : Int) + (rootMaxDelay m_g28_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g28_i0 : Int) := by
  rw [maxDelay_g28_i1, maxDelay_g28_i0]
  omega

theorem weightedOffset_g31_i0 :
    (-5 : Int) + (rootMaxDelay m_g31_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i3 : Int) := by
  rw [maxDelay_g31_i0, maxDelay_g31_i3]
  omega

theorem weightedOffset_g31_i19 :
    (-3 : Int) + (rootMaxDelay m_g31_i19 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i1 : Int) := by
  rw [maxDelay_g31_i19, maxDelay_g31_i1]
  omega

theorem weightedOffset_g31_i2 :
    (-5 : Int) + (rootMaxDelay m_g31_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i6 : Int) := by
  rw [maxDelay_g31_i2, maxDelay_g31_i6]
  omega

theorem weightedOffset_g31_i24 :
    (-5 : Int) + (rootMaxDelay m_g31_i24 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i6 : Int) := by
  rw [maxDelay_g31_i24, maxDelay_g31_i6]
  omega

theorem weightedOffset_g31_i18 :
    (-5 : Int) + (rootMaxDelay m_g31_i18 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i5 : Int) := by
  rw [maxDelay_g31_i18, maxDelay_g31_i5]
  omega

theorem weightedOffset_g31_i16 :
    (0 : Int) + (rootMaxDelay m_g31_i16 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i17 : Int) := by
  rw [maxDelay_g31_i16, maxDelay_g31_i17]
  omega

theorem weightedOffset_g31_i10 :
    (-5 : Int) + (rootMaxDelay m_g31_i10 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i23 : Int) := by
  rw [maxDelay_g31_i10, maxDelay_g31_i23]
  omega

theorem weightedOffset_g31_i11 :
    (-5 : Int) + (rootMaxDelay m_g31_i11 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i15 : Int) := by
  rw [maxDelay_g31_i11, maxDelay_g31_i15]
  omega

theorem weightedOffset_g31_i20 :
    (-5 : Int) + (rootMaxDelay m_g31_i20 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g31_i21 : Int) := by
  rw [maxDelay_g31_i20, maxDelay_g31_i21]
  omega

theorem weightedOffset_g32_i0 :
    (-37 : Int) + (rootMaxDelay m_g32_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g32_i1 : Int) := by
  rw [maxDelay_g32_i0, maxDelay_g32_i1]
  omega

theorem weightedOffset_g35_i1 :
    (-2 : Int) + (rootMaxDelay m_g35_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g35_i0 : Int) := by
  rw [maxDelay_g35_i1, maxDelay_g35_i0]
  omega

theorem weightedOffset_g37_i3 :
    (0 : Int) + (rootMaxDelay m_g37_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g37_i0 : Int) := by
  rw [maxDelay_g37_i3, maxDelay_g37_i0]
  omega

theorem weightedOffset_g38_i0 :
    (-5 : Int) + (rootMaxDelay m_g38_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g38_i2 : Int) := by
  rw [maxDelay_g38_i0, maxDelay_g38_i2]
  omega

theorem weightedOffset_g38_i1 :
    (-10 : Int) + (rootMaxDelay m_g38_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g38_i2 : Int) := by
  rw [maxDelay_g38_i1, maxDelay_g38_i2]
  omega

theorem weightedOffset_g39_i1 :
    (-7 : Int) + (rootMaxDelay m_g39_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g39_i0 : Int) := by
  rw [maxDelay_g39_i1, maxDelay_g39_i0]
  omega

theorem weightedOffset_g40_i0 :
    (-33 : Int) + (rootMaxDelay m_g40_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g40_i1 : Int) := by
  rw [maxDelay_g40_i0, maxDelay_g40_i1]
  omega

theorem weightedOffset_g46_i0 :
    (-3 : Int) + (rootMaxDelay m_g46_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g46_i1 : Int) := by
  rw [maxDelay_g46_i0, maxDelay_g46_i1]
  omega

theorem weightedOffset_g49_i0 :
    (0 : Int) + (rootMaxDelay m_g49_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g49_i1 : Int) := by
  rw [maxDelay_g49_i0, maxDelay_g49_i1]
  omega

theorem weightedOffset_g52_i1 :
    (-6 : Int) + (rootMaxDelay m_g52_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g52_i0 : Int) := by
  rw [maxDelay_g52_i1, maxDelay_g52_i0]
  omega

theorem weightedOffset_g52_i2 :
    (-9 : Int) + (rootMaxDelay m_g52_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g52_i0 : Int) := by
  rw [maxDelay_g52_i2, maxDelay_g52_i0]
  omega

theorem weightedOffset_g52_i3 :
    (-9 : Int) + (rootMaxDelay m_g52_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g52_i0 : Int) := by
  rw [maxDelay_g52_i3, maxDelay_g52_i0]
  omega

theorem weightedOffset_g55_i1 :
    (0 : Int) + (rootMaxDelay m_g55_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g55_i0 : Int) := by
  rw [maxDelay_g55_i1, maxDelay_g55_i0]
  omega

theorem weightedOffset_g59_i0 :
    (-5 : Int) + (rootMaxDelay m_g59_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g59_i1 : Int) := by
  rw [maxDelay_g59_i0, maxDelay_g59_i1]
  omega

theorem weightedOffset_g61_i2 :
    (0 : Int) + (rootMaxDelay m_g61_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g61_i0 : Int) := by
  rw [maxDelay_g61_i2, maxDelay_g61_i0]
  omega

theorem weightedOffset_g62_i1 :
    (-20 : Int) + (rootMaxDelay m_g62_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g62_i0 : Int) := by
  rw [maxDelay_g62_i1, maxDelay_g62_i0]
  omega

theorem weightedOffset_g66_i1 :
    (-3 : Int) + (rootMaxDelay m_g66_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g66_i0 : Int) := by
  rw [maxDelay_g66_i1, maxDelay_g66_i0]
  omega

theorem weightedOffset_g68_i1 :
    (0 : Int) + (rootMaxDelay m_g68_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g68_i0 : Int) := by
  rw [maxDelay_g68_i1, maxDelay_g68_i0]
  omega

theorem weightedOffset_g70_i31 :
    (-3 : Int) + (rootMaxDelay m_g70_i31 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i27 : Int) := by
  rw [maxDelay_g70_i31, maxDelay_g70_i27]
  omega

theorem weightedOffset_g70_i10 :
    (0 : Int) + (rootMaxDelay m_g70_i10 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i1 : Int) := by
  rw [maxDelay_g70_i10, maxDelay_g70_i1]
  omega

theorem weightedOffset_g70_i34 :
    (-5 : Int) + (rootMaxDelay m_g70_i34 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i2 : Int) := by
  rw [maxDelay_g70_i34, maxDelay_g70_i2]
  omega

theorem weightedOffset_g70_i5 :
    (-3 : Int) + (rootMaxDelay m_g70_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i42 : Int) := by
  rw [maxDelay_g70_i5, maxDelay_g70_i42]
  omega

theorem weightedOffset_g70_i3 :
    (-5 : Int) + (rootMaxDelay m_g70_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i30 : Int) := by
  rw [maxDelay_g70_i3, maxDelay_g70_i30]
  omega

theorem weightedOffset_g70_i28 :
    (-5 : Int) + (rootMaxDelay m_g70_i28 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i30 : Int) := by
  rw [maxDelay_g70_i28, maxDelay_g70_i30]
  omega

theorem weightedOffset_g70_i4 :
    (0 : Int) + (rootMaxDelay m_g70_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i21 : Int) := by
  rw [maxDelay_g70_i4, maxDelay_g70_i21]
  omega

theorem weightedOffset_g70_i6 :
    (-5 : Int) + (rootMaxDelay m_g70_i6 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i26 : Int) := by
  rw [maxDelay_g70_i6, maxDelay_g70_i26]
  omega

theorem weightedOffset_g70_i50 :
    (-5 : Int) + (rootMaxDelay m_g70_i50 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i26 : Int) := by
  rw [maxDelay_g70_i50, maxDelay_g70_i26]
  omega

theorem weightedOffset_g70_i7 :
    (-5 : Int) + (rootMaxDelay m_g70_i7 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i8 : Int) := by
  rw [maxDelay_g70_i7, maxDelay_g70_i8]
  omega

theorem weightedOffset_g70_i13 :
    (-3 : Int) + (rootMaxDelay m_g70_i13 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i47 : Int) := by
  rw [maxDelay_g70_i13, maxDelay_g70_i47]
  omega

theorem weightedOffset_g70_i49 :
    (-3 : Int) + (rootMaxDelay m_g70_i49 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i48 : Int) := by
  rw [maxDelay_g70_i49, maxDelay_g70_i48]
  omega

theorem weightedOffset_g70_i11 :
    (0 : Int) + (rootMaxDelay m_g70_i11 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i37 : Int) := by
  rw [maxDelay_g70_i11, maxDelay_g70_i37]
  omega

theorem weightedOffset_g70_i12 :
    (-5 : Int) + (rootMaxDelay m_g70_i12 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i20 : Int) := by
  rw [maxDelay_g70_i12, maxDelay_g70_i20]
  omega

theorem weightedOffset_g70_i22 :
    (-5 : Int) + (rootMaxDelay m_g70_i22 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i18 : Int) := by
  rw [maxDelay_g70_i22, maxDelay_g70_i18]
  omega

theorem weightedOffset_g70_i25 :
    (-5 : Int) + (rootMaxDelay m_g70_i25 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i43 : Int) := by
  rw [maxDelay_g70_i25, maxDelay_g70_i43]
  omega

theorem weightedOffset_g70_i29 :
    (-3 : Int) + (rootMaxDelay m_g70_i29 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i46 : Int) := by
  rw [maxDelay_g70_i29, maxDelay_g70_i46]
  omega

theorem weightedOffset_g70_i32 :
    (-3 : Int) + (rootMaxDelay m_g70_i32 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i44 : Int) := by
  rw [maxDelay_g70_i32, maxDelay_g70_i44]
  omega

theorem weightedOffset_g70_i51 :
    (-5 : Int) + (rootMaxDelay m_g70_i51 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i38 : Int) := by
  rw [maxDelay_g70_i51, maxDelay_g70_i38]
  omega

theorem weightedOffset_g70_i35 :
    (-5 : Int) + (rootMaxDelay m_g70_i35 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i36 : Int) := by
  rw [maxDelay_g70_i35, maxDelay_g70_i36]
  omega

theorem weightedOffset_g70_i39 :
    (-5 : Int) + (rootMaxDelay m_g70_i39 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g70_i36 : Int) := by
  rw [maxDelay_g70_i39, maxDelay_g70_i36]
  omega

theorem weightedOffset_g73_i0 :
    (-4 : Int) + (rootMaxDelay m_g73_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g73_i1 : Int) := by
  rw [maxDelay_g73_i0, maxDelay_g73_i1]
  omega

theorem weightedOffset_g76_i0 :
    (-5 : Int) + (rootMaxDelay m_g76_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g76_i1 : Int) := by
  rw [maxDelay_g76_i0, maxDelay_g76_i1]
  omega

theorem weightedOffset_g88_i0 :
    (-29 : Int) + (rootMaxDelay m_g88_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g88_i1 : Int) := by
  rw [maxDelay_g88_i0, maxDelay_g88_i1]
  omega

theorem weightedOffset_g89_i2 :
    (-3 : Int) + (rootMaxDelay m_g89_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g89_i1 : Int) := by
  rw [maxDelay_g89_i2, maxDelay_g89_i1]
  omega

theorem weightedOffset_g93_i0 :
    (-1 : Int) + (rootMaxDelay m_g93_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g93_i1 : Int) := by
  rw [maxDelay_g93_i0, maxDelay_g93_i1]
  omega

theorem weightedOffset_g94_i1 :
    (0 : Int) + (rootMaxDelay m_g94_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g94_i0 : Int) := by
  rw [maxDelay_g94_i1, maxDelay_g94_i0]
  omega

theorem weightedOffset_g97_i1 :
    (-2 : Int) + (rootMaxDelay m_g97_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g97_i0 : Int) := by
  rw [maxDelay_g97_i1, maxDelay_g97_i0]
  omega

theorem weightedOffset_g98_i0 :
    (-9 : Int) + (rootMaxDelay m_g98_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g98_i2 : Int) := by
  rw [maxDelay_g98_i0, maxDelay_g98_i2]
  omega

theorem weightedOffset_g98_i1 :
    (-3 : Int) + (rootMaxDelay m_g98_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g98_i2 : Int) := by
  rw [maxDelay_g98_i1, maxDelay_g98_i2]
  omega

theorem weightedOffset_g101_i1 :
    (0 : Int) + (rootMaxDelay m_g101_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g101_i0 : Int) := by
  rw [maxDelay_g101_i1, maxDelay_g101_i0]
  omega

theorem weightedOffset_g106_i1 :
    (-5 : Int) + (rootMaxDelay m_g106_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g106_i0 : Int) := by
  rw [maxDelay_g106_i1, maxDelay_g106_i0]
  omega

theorem weightedOffset_g106_i2 :
    (-6 : Int) + (rootMaxDelay m_g106_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g106_i0 : Int) := by
  rw [maxDelay_g106_i2, maxDelay_g106_i0]
  omega

theorem weightedOffset_g107_i1 :
    (0 : Int) + (rootMaxDelay m_g107_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g107_i0 : Int) := by
  rw [maxDelay_g107_i1, maxDelay_g107_i0]
  omega

theorem weightedOffset_g108_i1 :
    (0 : Int) + (rootMaxDelay m_g108_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g108_i0 : Int) := by
  rw [maxDelay_g108_i1, maxDelay_g108_i0]
  omega

theorem weightedOffset_g109_i2 :
    (-19 : Int) + (rootMaxDelay m_g109_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g109_i0 : Int) := by
  rw [maxDelay_g109_i2, maxDelay_g109_i0]
  omega

theorem weightedOffset_g109_i3 :
    (-19 : Int) + (rootMaxDelay m_g109_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g109_i1 : Int) := by
  rw [maxDelay_g109_i3, maxDelay_g109_i1]
  omega

theorem weightedOffset_g117_i1 :
    (-5 : Int) + (rootMaxDelay m_g117_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g117_i0 : Int) := by
  rw [maxDelay_g117_i1, maxDelay_g117_i0]
  omega

theorem weightedOffset_g118_i0 :
    (0 : Int) + (rootMaxDelay m_g118_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g118_i1 : Int) := by
  rw [maxDelay_g118_i0, maxDelay_g118_i1]
  omega

theorem weightedOffset_g120_i1 :
    (0 : Int) + (rootMaxDelay m_g120_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g120_i0 : Int) := by
  rw [maxDelay_g120_i1, maxDelay_g120_i0]
  omega

theorem weightedOffset_g121_i1 :
    (-8 : Int) + (rootMaxDelay m_g121_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g121_i0 : Int) := by
  rw [maxDelay_g121_i1, maxDelay_g121_i0]
  omega

theorem weightedOffset_g125_i0 :
    (-6 : Int) + (rootMaxDelay m_g125_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g125_i4 : Int) := by
  rw [maxDelay_g125_i0, maxDelay_g125_i4]
  omega

theorem weightedOffset_g125_i1 :
    (-1 : Int) + (rootMaxDelay m_g125_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g125_i4 : Int) := by
  rw [maxDelay_g125_i1, maxDelay_g125_i4]
  omega

theorem weightedOffset_g125_i3 :
    (-6 : Int) + (rootMaxDelay m_g125_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g125_i2 : Int) := by
  rw [maxDelay_g125_i3, maxDelay_g125_i2]
  omega

theorem weightedOffset_g127_i1 :
    (-3 : Int) + (rootMaxDelay m_g127_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g127_i0 : Int) := by
  rw [maxDelay_g127_i1, maxDelay_g127_i0]
  omega

theorem weightedOffset_g128_i1 :
    (0 : Int) + (rootMaxDelay m_g128_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g128_i0 : Int) := by
  rw [maxDelay_g128_i1, maxDelay_g128_i0]
  omega

theorem weightedOffset_g131_i5 :
    (-1 : Int) + (rootMaxDelay m_g131_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g131_i4 : Int) := by
  rw [maxDelay_g131_i5, maxDelay_g131_i4]
  omega

theorem weightedOffset_g138_i1 :
    (-8 : Int) + (rootMaxDelay m_g138_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g138_i0 : Int) := by
  rw [maxDelay_g138_i1, maxDelay_g138_i0]
  omega

theorem weightedOffset_g139_i0 :
    (-5 : Int) + (rootMaxDelay m_g139_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i29 : Int) := by
  rw [maxDelay_g139_i0, maxDelay_g139_i29]
  omega

theorem weightedOffset_g139_i1 :
    (-5 : Int) + (rootMaxDelay m_g139_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i13 : Int) := by
  rw [maxDelay_g139_i1, maxDelay_g139_i13]
  omega

theorem weightedOffset_g139_i30 :
    (-5 : Int) + (rootMaxDelay m_g139_i30 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i20 : Int) := by
  rw [maxDelay_g139_i30, maxDelay_g139_i20]
  omega

theorem weightedOffset_g139_i23 :
    (-5 : Int) + (rootMaxDelay m_g139_i23 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i3 : Int) := by
  rw [maxDelay_g139_i23, maxDelay_g139_i3]
  omega

theorem weightedOffset_g139_i4 :
    (-5 : Int) + (rootMaxDelay m_g139_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i10 : Int) := by
  rw [maxDelay_g139_i4, maxDelay_g139_i10]
  omega

theorem weightedOffset_g139_i5 :
    (-5 : Int) + (rootMaxDelay m_g139_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i31 : Int) := by
  rw [maxDelay_g139_i5, maxDelay_g139_i31]
  omega

theorem weightedOffset_g139_i6 :
    (-5 : Int) + (rootMaxDelay m_g139_i6 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i7 : Int) := by
  rw [maxDelay_g139_i6, maxDelay_g139_i7]
  omega

theorem weightedOffset_g139_i26 :
    (-3 : Int) + (rootMaxDelay m_g139_i26 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i24 : Int) := by
  rw [maxDelay_g139_i26, maxDelay_g139_i24]
  omega

theorem weightedOffset_g139_i9 :
    (-5 : Int) + (rootMaxDelay m_g139_i9 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i27 : Int) := by
  rw [maxDelay_g139_i9, maxDelay_g139_i27]
  omega

theorem weightedOffset_g139_i14 :
    (-3 : Int) + (rootMaxDelay m_g139_i14 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g139_i21 : Int) := by
  rw [maxDelay_g139_i14, maxDelay_g139_i21]
  omega

theorem weightedOffset_g140_i0 :
    (-4 : Int) + (rootMaxDelay m_g140_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g140_i1 : Int) := by
  rw [maxDelay_g140_i0, maxDelay_g140_i1]
  omega

theorem weightedOffset_g141_i1 :
    (0 : Int) + (rootMaxDelay m_g141_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g141_i0 : Int) := by
  rw [maxDelay_g141_i1, maxDelay_g141_i0]
  omega

theorem weightedOffset_g142_i1 :
    (-35 : Int) + (rootMaxDelay m_g142_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g142_i0 : Int) := by
  rw [maxDelay_g142_i1, maxDelay_g142_i0]
  omega

theorem weightedOffset_g146_i2 :
    (0 : Int) + (rootMaxDelay m_g146_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g146_i0 : Int) := by
  rw [maxDelay_g146_i2, maxDelay_g146_i0]
  omega

theorem weightedOffset_g146_i4 :
    (0 : Int) + (rootMaxDelay m_g146_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g146_i1 : Int) := by
  rw [maxDelay_g146_i4, maxDelay_g146_i1]
  omega

theorem weightedOffset_g146_i5 :
    (0 : Int) + (rootMaxDelay m_g146_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g146_i3 : Int) := by
  rw [maxDelay_g146_i5, maxDelay_g146_i3]
  omega

theorem weightedOffset_g150_i0 :
    (-4 : Int) + (rootMaxDelay m_g150_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g150_i1 : Int) := by
  rw [maxDelay_g150_i0, maxDelay_g150_i1]
  omega

theorem weightedOffset_g167_i1 :
    (0 : Int) + (rootMaxDelay m_g167_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g167_i0 : Int) := by
  rw [maxDelay_g167_i1, maxDelay_g167_i0]
  omega

theorem weightedOffset_g173_i1 :
    (0 : Int) + (rootMaxDelay m_g173_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g173_i0 : Int) := by
  rw [maxDelay_g173_i1, maxDelay_g173_i0]
  omega

theorem weightedOffset_g173_i2 :
    (-3 : Int) + (rootMaxDelay m_g173_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g173_i0 : Int) := by
  rw [maxDelay_g173_i2, maxDelay_g173_i0]
  omega

theorem weightedOffset_g176_i0 :
    (-5 : Int) + (rootMaxDelay m_g176_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g176_i1 : Int) := by
  rw [maxDelay_g176_i0, maxDelay_g176_i1]
  omega

theorem weightedOffset_g177_i1 :
    (-5 : Int) + (rootMaxDelay m_g177_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g177_i0 : Int) := by
  rw [maxDelay_g177_i1, maxDelay_g177_i0]
  omega

theorem weightedOffset_g177_i2 :
    (-5 : Int) + (rootMaxDelay m_g177_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g177_i6 : Int) := by
  rw [maxDelay_g177_i2, maxDelay_g177_i6]
  omega

theorem weightedOffset_g177_i7 :
    (-5 : Int) + (rootMaxDelay m_g177_i7 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g177_i4 : Int) := by
  rw [maxDelay_g177_i7, maxDelay_g177_i4]
  omega

theorem weightedOffset_g177_i13 :
    (-5 : Int) + (rootMaxDelay m_g177_i13 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g177_i4 : Int) := by
  rw [maxDelay_g177_i13, maxDelay_g177_i4]
  omega

theorem weightedOffset_g177_i5 :
    (0 : Int) + (rootMaxDelay m_g177_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g177_i8 : Int) := by
  rw [maxDelay_g177_i5, maxDelay_g177_i8]
  omega

theorem weightedOffset_g177_i10 :
    (-3 : Int) + (rootMaxDelay m_g177_i10 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g177_i15 : Int) := by
  rw [maxDelay_g177_i10, maxDelay_g177_i15]
  omega

theorem weightedOffset_g188_i3 :
    (0 : Int) + (rootMaxDelay m_g188_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g188_i2 : Int) := by
  rw [maxDelay_g188_i3, maxDelay_g188_i2]
  omega

theorem weightedOffset_g191_i0 :
    (-5 : Int) + (rootMaxDelay m_g191_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g191_i1 : Int) := by
  rw [maxDelay_g191_i0, maxDelay_g191_i1]
  omega

theorem weightedOffset_g191_i3 :
    (0 : Int) + (rootMaxDelay m_g191_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g191_i2 : Int) := by
  rw [maxDelay_g191_i3, maxDelay_g191_i2]
  omega

theorem weightedOffset_g192_i0 :
    (-5 : Int) + (rootMaxDelay m_g192_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i19 : Int) := by
  rw [maxDelay_g192_i0, maxDelay_g192_i19]
  omega

theorem weightedOffset_g192_i1 :
    (-15 : Int) + (rootMaxDelay m_g192_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i6 : Int) := by
  rw [maxDelay_g192_i1, maxDelay_g192_i6]
  omega

theorem weightedOffset_g192_i17 :
    (-20 : Int) + (rootMaxDelay m_g192_i17 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i6 : Int) := by
  rw [maxDelay_g192_i17, maxDelay_g192_i6]
  omega

theorem weightedOffset_g192_i25 :
    (-5 : Int) + (rootMaxDelay m_g192_i25 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i11 : Int) := by
  rw [maxDelay_g192_i25, maxDelay_g192_i11]
  omega

theorem weightedOffset_g192_i15 :
    (-24 : Int) + (rootMaxDelay m_g192_i15 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i3 : Int) := by
  rw [maxDelay_g192_i15, maxDelay_g192_i3]
  omega

theorem weightedOffset_g192_i24 :
    (-19 : Int) + (rootMaxDelay m_g192_i24 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i3 : Int) := by
  rw [maxDelay_g192_i24, maxDelay_g192_i3]
  omega

theorem weightedOffset_g192_i4 :
    (-3 : Int) + (rootMaxDelay m_g192_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i22 : Int) := by
  rw [maxDelay_g192_i4, maxDelay_g192_i22]
  omega

theorem weightedOffset_g192_i5 :
    (-3 : Int) + (rootMaxDelay m_g192_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i23 : Int) := by
  rw [maxDelay_g192_i5, maxDelay_g192_i23]
  omega

theorem weightedOffset_g192_i7 :
    (-3 : Int) + (rootMaxDelay m_g192_i7 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i16 : Int) := by
  rw [maxDelay_g192_i7, maxDelay_g192_i16]
  omega

theorem weightedOffset_g192_i20 :
    (-3 : Int) + (rootMaxDelay m_g192_i20 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g192_i9 : Int) := by
  rw [maxDelay_g192_i20, maxDelay_g192_i9]
  omega

theorem weightedOffset_g195_i0 :
    (-5 : Int) + (rootMaxDelay m_g195_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g195_i3 : Int) := by
  rw [maxDelay_g195_i0, maxDelay_g195_i3]
  omega

theorem weightedOffset_g195_i1 :
    (-2 : Int) + (rootMaxDelay m_g195_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g195_i2 : Int) := by
  rw [maxDelay_g195_i1, maxDelay_g195_i2]
  omega

theorem weightedOffset_g200_i3 :
    (-1007 : Int) + (rootMaxDelay m_g200_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g200_i0 : Int) := by
  rw [maxDelay_g200_i3, maxDelay_g200_i0]
  omega

theorem weightedOffset_g200_i1 :
    (-1009 : Int) + (rootMaxDelay m_g200_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g200_i2 : Int) := by
  rw [maxDelay_g200_i1, maxDelay_g200_i2]
  omega

theorem weightedOffset_g201_i0 :
    (-3 : Int) + (rootMaxDelay m_g201_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g201_i1 : Int) := by
  rw [maxDelay_g201_i0, maxDelay_g201_i1]
  omega

theorem weightedOffset_g203_i0 :
    (-13 : Int) + (rootMaxDelay m_g203_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g203_i2 : Int) := by
  rw [maxDelay_g203_i0, maxDelay_g203_i2]
  omega

theorem weightedOffset_g203_i3 :
    (-13 : Int) + (rootMaxDelay m_g203_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g203_i1 : Int) := by
  rw [maxDelay_g203_i3, maxDelay_g203_i1]
  omega

theorem weightedOffset_g204_i0 :
    (-5 : Int) + (rootMaxDelay m_g204_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g204_i4 : Int) := by
  rw [maxDelay_g204_i0, maxDelay_g204_i4]
  omega

theorem weightedOffset_g204_i2 :
    (-5 : Int) + (rootMaxDelay m_g204_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g204_i5 : Int) := by
  rw [maxDelay_g204_i2, maxDelay_g204_i5]
  omega

theorem weightedOffset_g204_i6 :
    (-5 : Int) + (rootMaxDelay m_g204_i6 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g204_i3 : Int) := by
  rw [maxDelay_g204_i6, maxDelay_g204_i3]
  omega

theorem weightedOffset_g205_i0 :
    (-10 : Int) + (rootMaxDelay m_g205_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g205_i2 : Int) := by
  rw [maxDelay_g205_i0, maxDelay_g205_i2]
  omega

theorem weightedOffset_g205_i1 :
    (-7 : Int) + (rootMaxDelay m_g205_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g205_i2 : Int) := by
  rw [maxDelay_g205_i1, maxDelay_g205_i2]
  omega

theorem weightedOffset_g205_i3 :
    (-3 : Int) + (rootMaxDelay m_g205_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g205_i2 : Int) := by
  rw [maxDelay_g205_i3, maxDelay_g205_i2]
  omega

theorem weightedOffset_g206_i1 :
    (-6 : Int) + (rootMaxDelay m_g206_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g206_i0 : Int) := by
  rw [maxDelay_g206_i1, maxDelay_g206_i0]
  omega

theorem weightedOffset_g211_i1 :
    (0 : Int) + (rootMaxDelay m_g211_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g211_i0 : Int) := by
  rw [maxDelay_g211_i1, maxDelay_g211_i0]
  omega

theorem weightedOffset_g217_i1 :
    (0 : Int) + (rootMaxDelay m_g217_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g217_i0 : Int) := by
  rw [maxDelay_g217_i1, maxDelay_g217_i0]
  omega

theorem weightedOffset_g218_i1 :
    (-4 : Int) + (rootMaxDelay m_g218_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g218_i0 : Int) := by
  rw [maxDelay_g218_i1, maxDelay_g218_i0]
  omega

theorem weightedOffset_g226_i0 :
    (-12 : Int) + (rootMaxDelay m_g226_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g226_i1 : Int) := by
  rw [maxDelay_g226_i0, maxDelay_g226_i1]
  omega

theorem weightedOffset_g231_i1 :
    (-14 : Int) + (rootMaxDelay m_g231_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g231_i0 : Int) := by
  rw [maxDelay_g231_i1, maxDelay_g231_i0]
  omega

theorem weightedOffset_g232_i1 :
    (-5 : Int) + (rootMaxDelay m_g232_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g232_i0 : Int) := by
  rw [maxDelay_g232_i1, maxDelay_g232_i0]
  omega

theorem weightedOffset_g236_i3 :
    (-4 : Int) + (rootMaxDelay m_g236_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g236_i0 : Int) := by
  rw [maxDelay_g236_i3, maxDelay_g236_i0]
  omega

theorem weightedOffset_g236_i4 :
    (0 : Int) + (rootMaxDelay m_g236_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g236_i1 : Int) := by
  rw [maxDelay_g236_i4, maxDelay_g236_i1]
  omega

theorem weightedOffset_g236_i2 :
    (-2 : Int) + (rootMaxDelay m_g236_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g236_i5 : Int) := by
  rw [maxDelay_g236_i2, maxDelay_g236_i5]
  omega

theorem weightedOffset_g237_i1 :
    (-29 : Int) + (rootMaxDelay m_g237_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g237_i0 : Int) := by
  rw [maxDelay_g237_i1, maxDelay_g237_i0]
  omega

theorem weightedOffset_g238_i3 :
    (0 : Int) + (rootMaxDelay m_g238_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g238_i0 : Int) := by
  rw [maxDelay_g238_i3, maxDelay_g238_i0]
  omega

theorem weightedOffset_g238_i2 :
    (0 : Int) + (rootMaxDelay m_g238_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g238_i1 : Int) := by
  rw [maxDelay_g238_i2, maxDelay_g238_i1]
  omega

theorem weightedOffset_g246_i1 :
    (-4 : Int) + (rootMaxDelay m_g246_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g246_i0 : Int) := by
  rw [maxDelay_g246_i1, maxDelay_g246_i0]
  omega

theorem weightedOffset_g252_i1 :
    (0 : Int) + (rootMaxDelay m_g252_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g252_i0 : Int) := by
  rw [maxDelay_g252_i1, maxDelay_g252_i0]
  omega

theorem weightedOffset_g255_i1 :
    (0 : Int) + (rootMaxDelay m_g255_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g255_i0 : Int) := by
  rw [maxDelay_g255_i1, maxDelay_g255_i0]
  omega

theorem weightedOffset_g259_i1 :
    (-1 : Int) + (rootMaxDelay m_g259_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g259_i0 : Int) := by
  rw [maxDelay_g259_i1, maxDelay_g259_i0]
  omega

theorem weightedOffset_g260_i1 :
    (0 : Int) + (rootMaxDelay m_g260_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g260_i0 : Int) := by
  rw [maxDelay_g260_i1, maxDelay_g260_i0]
  omega

theorem weightedOffset_g265_i3 :
    (-4 : Int) + (rootMaxDelay m_g265_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i0 : Int) := by
  rw [maxDelay_g265_i3, maxDelay_g265_i0]
  omega

theorem weightedOffset_g265_i9 :
    (-2 : Int) + (rootMaxDelay m_g265_i9 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i1 : Int) := by
  rw [maxDelay_g265_i9, maxDelay_g265_i1]
  omega

theorem weightedOffset_g265_i11 :
    (-2 : Int) + (rootMaxDelay m_g265_i11 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i1 : Int) := by
  rw [maxDelay_g265_i11, maxDelay_g265_i1]
  omega

theorem weightedOffset_g265_i12 :
    (-4 : Int) + (rootMaxDelay m_g265_i12 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i2 : Int) := by
  rw [maxDelay_g265_i12, maxDelay_g265_i2]
  omega

theorem weightedOffset_g265_i13 :
    (-4 : Int) + (rootMaxDelay m_g265_i13 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i2 : Int) := by
  rw [maxDelay_g265_i13, maxDelay_g265_i2]
  omega

theorem weightedOffset_g265_i4 :
    (-6 : Int) + (rootMaxDelay m_g265_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i6 : Int) := by
  rw [maxDelay_g265_i4, maxDelay_g265_i6]
  omega

theorem weightedOffset_g265_i5 :
    (-2 : Int) + (rootMaxDelay m_g265_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i7 : Int) := by
  rw [maxDelay_g265_i5, maxDelay_g265_i7]
  omega

theorem weightedOffset_g265_i14 :
    (0 : Int) + (rootMaxDelay m_g265_i14 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i7 : Int) := by
  rw [maxDelay_g265_i14, maxDelay_g265_i7]
  omega

theorem weightedOffset_g265_i10 :
    (-4 : Int) + (rootMaxDelay m_g265_i10 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g265_i8 : Int) := by
  rw [maxDelay_g265_i10, maxDelay_g265_i8]
  omega

theorem weightedOffset_g267_i0 :
    (0 : Int) + (rootMaxDelay m_g267_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g267_i1 : Int) := by
  rw [maxDelay_g267_i0, maxDelay_g267_i1]
  omega

theorem weightedOffset_g271_i0 :
    (-14 : Int) + (rootMaxDelay m_g271_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g271_i1 : Int) := by
  rw [maxDelay_g271_i0, maxDelay_g271_i1]
  omega

theorem weightedOffset_g276_i1 :
    (-1 : Int) + (rootMaxDelay m_g276_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g276_i0 : Int) := by
  rw [maxDelay_g276_i1, maxDelay_g276_i0]
  omega

theorem weightedOffset_g289_i0 :
    (-4 : Int) + (rootMaxDelay m_g289_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g289_i1 : Int) := by
  rw [maxDelay_g289_i0, maxDelay_g289_i1]
  omega

theorem weightedOffset_g297_i4 :
    (0 : Int) + (rootMaxDelay m_g297_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g297_i3 : Int) := by
  rw [maxDelay_g297_i4, maxDelay_g297_i3]
  omega

theorem weightedOffset_g297_i7 :
    (0 : Int) + (rootMaxDelay m_g297_i7 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g297_i6 : Int) := by
  rw [maxDelay_g297_i7, maxDelay_g297_i6]
  omega

theorem weightedOffset_g303_i0 :
    (-3 : Int) + (rootMaxDelay m_g303_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g303_i1 : Int) := by
  rw [maxDelay_g303_i0, maxDelay_g303_i1]
  omega

theorem weightedOffset_g313_i1 :
    (0 : Int) + (rootMaxDelay m_g313_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g313_i2 : Int) := by
  rw [maxDelay_g313_i1, maxDelay_g313_i2]
  omega

theorem weightedOffset_g315_i3 :
    (0 : Int) + (rootMaxDelay m_g315_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g315_i0 : Int) := by
  rw [maxDelay_g315_i3, maxDelay_g315_i0]
  omega

theorem weightedOffset_g315_i2 :
    (0 : Int) + (rootMaxDelay m_g315_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g315_i1 : Int) := by
  rw [maxDelay_g315_i2, maxDelay_g315_i1]
  omega

theorem weightedOffset_g317_i1 :
    (0 : Int) + (rootMaxDelay m_g317_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g317_i0 : Int) := by
  rw [maxDelay_g317_i1, maxDelay_g317_i0]
  omega

theorem weightedOffset_g318_i1 :
    (0 : Int) + (rootMaxDelay m_g318_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g318_i0 : Int) := by
  rw [maxDelay_g318_i1, maxDelay_g318_i0]
  omega

theorem weightedOffset_g320_i1 :
    (0 : Int) + (rootMaxDelay m_g320_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g320_i0 : Int) := by
  rw [maxDelay_g320_i1, maxDelay_g320_i0]
  omega

theorem weightedOffset_g322_i2 :
    (0 : Int) + (rootMaxDelay m_g322_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g322_i0 : Int) := by
  rw [maxDelay_g322_i2, maxDelay_g322_i0]
  omega

theorem weightedOffset_g322_i1 :
    (0 : Int) + (rootMaxDelay m_g322_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g322_i3 : Int) := by
  rw [maxDelay_g322_i1, maxDelay_g322_i3]
  omega

theorem weightedOffset_g326_i1 :
    (0 : Int) + (rootMaxDelay m_g326_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g326_i0 : Int) := by
  rw [maxDelay_g326_i1, maxDelay_g326_i0]
  omega

theorem weightedOffset_g328_i1 :
    (-24 : Int) + (rootMaxDelay m_g328_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g328_i0 : Int) := by
  rw [maxDelay_g328_i1, maxDelay_g328_i0]
  omega

theorem weightedOffset_g328_i3 :
    (-26 : Int) + (rootMaxDelay m_g328_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g328_i2 : Int) := by
  rw [maxDelay_g328_i3, maxDelay_g328_i2]
  omega

theorem weightedOffset_g333_i3 :
    (0 : Int) + (rootMaxDelay m_g333_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g333_i2 : Int) := by
  rw [maxDelay_g333_i3, maxDelay_g333_i2]
  omega

theorem weightedOffset_g344_i1 :
    (0 : Int) + (rootMaxDelay m_g344_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g344_i0 : Int) := by
  rw [maxDelay_g344_i1, maxDelay_g344_i0]
  omega

theorem weightedOffset_g354_i0 :
    (-3 : Int) + (rootMaxDelay m_g354_i0 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g354_i3 : Int) := by
  rw [maxDelay_g354_i0, maxDelay_g354_i3]
  omega

theorem weightedOffset_g354_i8 :
    (-5 : Int) + (rootMaxDelay m_g354_i8 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g354_i4 : Int) := by
  rw [maxDelay_g354_i8, maxDelay_g354_i4]
  omega

theorem weightedOffset_g356_i1 :
    (-309 : Int) + (rootMaxDelay m_g356_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g356_i0 : Int) := by
  rw [maxDelay_g356_i1, maxDelay_g356_i0]
  omega

theorem weightedOffset_g361_i1 :
    (-4 : Int) + (rootMaxDelay m_g361_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g361_i0 : Int) := by
  rw [maxDelay_g361_i1, maxDelay_g361_i0]
  omega

theorem weightedOffset_g363_i1 :
    (-5 : Int) + (rootMaxDelay m_g363_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g363_i0 : Int) := by
  rw [maxDelay_g363_i1, maxDelay_g363_i0]
  omega

theorem weightedOffset_g368_i2 :
    (-4 : Int) + (rootMaxDelay m_g368_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g368_i1 : Int) := by
  rw [maxDelay_g368_i2, maxDelay_g368_i1]
  omega

theorem weightedOffset_g369_i4 :
    (0 : Int) + (rootMaxDelay m_g369_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g369_i1 : Int) := by
  rw [maxDelay_g369_i4, maxDelay_g369_i1]
  omega

theorem weightedOffset_g370_i1 :
    (-4 : Int) + (rootMaxDelay m_g370_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g370_i0 : Int) := by
  rw [maxDelay_g370_i1, maxDelay_g370_i0]
  omega

theorem weightedOffset_g395_i3 :
    (0 : Int) + (rootMaxDelay m_g395_i3 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g395_i2 : Int) := by
  rw [maxDelay_g395_i3, maxDelay_g395_i2]
  omega

theorem weightedOffset_g421_i2 :
    (-4 : Int) + (rootMaxDelay m_g421_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g421_i0 : Int) := by
  rw [maxDelay_g421_i2, maxDelay_g421_i0]
  omega

theorem weightedOffset_g421_i4 :
    (0 : Int) + (rootMaxDelay m_g421_i4 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g421_i0 : Int) := by
  rw [maxDelay_g421_i4, maxDelay_g421_i0]
  omega

theorem weightedOffset_g421_i5 :
    (0 : Int) + (rootMaxDelay m_g421_i5 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g421_i1 : Int) := by
  rw [maxDelay_g421_i5, maxDelay_g421_i1]
  omega

theorem weightedOffset_g421_i7 :
    (-6 : Int) + (rootMaxDelay m_g421_i7 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g421_i3 : Int) := by
  rw [maxDelay_g421_i7, maxDelay_g421_i3]
  omega

theorem weightedOffset_g452_i1 :
    (-8 : Int) + (rootMaxDelay m_g452_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g452_i0 : Int) := by
  rw [maxDelay_g452_i1, maxDelay_g452_i0]
  omega

theorem weightedOffset_g455_i1 :
    (-6 : Int) + (rootMaxDelay m_g455_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g455_i2 : Int) := by
  rw [maxDelay_g455_i1, maxDelay_g455_i2]
  omega

theorem weightedOffset_g462_i2 :
    (0 : Int) + (rootMaxDelay m_g462_i2 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g462_i1 : Int) := by
  rw [maxDelay_g462_i2, maxDelay_g462_i1]
  omega

theorem weightedOffset_g491_i1 :
    (0 : Int) + (rootMaxDelay m_g491_i1 : Int) ≤
      (0 : Int) + (rootMaxDelay m_g491_i2 : Int) := by
  rw [maxDelay_g491_i1, maxDelay_g491_i2]
  omega

def AllDelaySets : Prop :=
    (delays (zeroNext m_g6_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g6_i4) 0 = [0]) ∧
    (delays (zeroNext m_g6_i3) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g6_i5) 0 = [0]) ∧
    (delays (zeroNext m_g7_i1) 0 = [0]) ∧
    (delays (zeroNext m_g7_i16) 0 = [0,1,2,3]) ∧
    (delays (zeroNext m_g7_i9) 0 = [0,1]) ∧
    (delays (zeroNext m_g7_i13) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g7_i3) 0 = [0]) ∧
    (delays (zeroNext m_g7_i10) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g7_i4) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g7_i5) 0 = [0]) ∧
    (delays (zeroNext m_g7_i6) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g7_i14) 0 = [0,1]) ∧
    (delays (zeroNext m_g7_i8) 0 = [0]) ∧
    (delays (zeroNext m_g7_i18) 0 = [0,1,2,3]) ∧
    (delays (zeroNext m_g9_i0) 0 = [0]) ∧
    (delays (zeroNext m_g9_i1) 0 = [0]) ∧
    (delays (zeroNext m_g12_i0) 0 = [0]) ∧
    (delays (zeroNext m_g12_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g12_i2) 0 = [0]) ∧
    (delays (zeroNext m_g13_i2) 0 = [0]) ∧
    (delays (zeroNext m_g13_i3) 0 = [0]) ∧
    (delays (zeroNext m_g20_i0) 0 = [0]) ∧
    (delays (zeroNext m_g20_i1) 0 = [0]) ∧
    (delays (zeroNext m_g23_i0) 0 = [0]) ∧
    (delays (zeroNext m_g23_i1) 0 = [0]) ∧
    (delays (zeroNext m_g23_i2) 0 = [0]) ∧
    (delays (zeroNext m_g28_i0) 0 = [0]) ∧
    (delays (zeroNext m_g28_i1) 0 = [0]) ∧
    (delays (zeroNext m_g31_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g31_i3) 0 = [0]) ∧
    (delays (zeroNext m_g31_i1) 0 = [0]) ∧
    (delays (zeroNext m_g31_i19) 0 = [0]) ∧
    (delays (zeroNext m_g31_i2) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g31_i6) 0 = [0]) ∧
    (delays (zeroNext m_g31_i24) 0 = [0]) ∧
    (delays (zeroNext m_g31_i5) 0 = [0]) ∧
    (delays (zeroNext m_g31_i18) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g31_i16) 0 = [0]) ∧
    (delays (zeroNext m_g31_i17) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g31_i10) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g31_i23) 0 = [0]) ∧
    (delays (zeroNext m_g31_i11) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g31_i15) 0 = [0,1]) ∧
    (delays (zeroNext m_g31_i20) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g31_i21) 0 = [0]) ∧
    (delays (zeroNext m_g32_i0) 0 = [0]) ∧
    (delays (zeroNext m_g32_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g35_i0) 0 = [0]) ∧
    (delays (zeroNext m_g35_i1) 0 = [0]) ∧
    (delays (zeroNext m_g37_i0) 0 = [0]) ∧
    (delays (zeroNext m_g37_i3) 0 = [0]) ∧
    (delays (zeroNext m_g38_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g38_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g38_i2) 0 = [0,1]) ∧
    (delays (zeroNext m_g39_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g39_i1) 0 = [0]) ∧
    (delays (zeroNext m_g40_i0) 0 = [0]) ∧
    (delays (zeroNext m_g40_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g46_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g46_i1) 0 = [0]) ∧
    (delays (zeroNext m_g49_i0) 0 = [0]) ∧
    (delays (zeroNext m_g49_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g52_i0) 0 = [0]) ∧
    (delays (zeroNext m_g52_i1) 0 = [0]) ∧
    (delays (zeroNext m_g52_i2) 0 = [0,1]) ∧
    (delays (zeroNext m_g52_i3) 0 = [0]) ∧
    (delays (zeroNext m_g55_i0) 0 = [0]) ∧
    (delays (zeroNext m_g55_i1) 0 = [0]) ∧
    (delays (zeroNext m_g59_i0) 0 = [0]) ∧
    (delays (zeroNext m_g59_i1) 0 = [0]) ∧
    (delays (zeroNext m_g61_i0) 0 = [0]) ∧
    (delays (zeroNext m_g61_i2) 0 = [0]) ∧
    (delays (zeroNext m_g62_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g62_i1) 0 = [0]) ∧
    (delays (zeroNext m_g66_i0) 0 = [0]) ∧
    (delays (zeroNext m_g66_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g68_i0) 0 = [0]) ∧
    (delays (zeroNext m_g68_i1) 0 = [0]) ∧
    (delays (zeroNext m_g70_i27) 0 = [0]) ∧
    (delays (zeroNext m_g70_i31) 0 = [0]) ∧
    (delays (zeroNext m_g70_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i10) 0 = [0]) ∧
    (delays (zeroNext m_g70_i2) 0 = [0]) ∧
    (delays (zeroNext m_g70_i34) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i5) 0 = [0]) ∧
    (delays (zeroNext m_g70_i42) 0 = [0]) ∧
    (delays (zeroNext m_g70_i3) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i28) 0 = [0]) ∧
    (delays (zeroNext m_g70_i30) 0 = [0]) ∧
    (delays (zeroNext m_g70_i4) 0 = [0]) ∧
    (delays (zeroNext m_g70_i21) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i6) 0 = [0]) ∧
    (delays (zeroNext m_g70_i26) 0 = [0]) ∧
    (delays (zeroNext m_g70_i50) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i7) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i8) 0 = [0]) ∧
    (delays (zeroNext m_g70_i13) 0 = [0]) ∧
    (delays (zeroNext m_g70_i47) 0 = [0]) ∧
    (delays (zeroNext m_g70_i48) 0 = [0]) ∧
    (delays (zeroNext m_g70_i49) 0 = [0]) ∧
    (delays (zeroNext m_g70_i11) 0 = [0]) ∧
    (delays (zeroNext m_g70_i37) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i12) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i20) 0 = [0]) ∧
    (delays (zeroNext m_g70_i18) 0 = [0]) ∧
    (delays (zeroNext m_g70_i22) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i25) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i43) 0 = [0]) ∧
    (delays (zeroNext m_g70_i29) 0 = [0]) ∧
    (delays (zeroNext m_g70_i46) 0 = [0]) ∧
    (delays (zeroNext m_g70_i32) 0 = [0]) ∧
    (delays (zeroNext m_g70_i44) 0 = [0]) ∧
    (delays (zeroNext m_g70_i38) 0 = [0]) ∧
    (delays (zeroNext m_g70_i51) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g70_i35) 0 = [0]) ∧
    (delays (zeroNext m_g70_i36) 0 = [0]) ∧
    (delays (zeroNext m_g70_i39) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g73_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g73_i1) 0 = [0]) ∧
    (delays (zeroNext m_g76_i0) 0 = [0]) ∧
    (delays (zeroNext m_g76_i1) 0 = [0]) ∧
    (delays (zeroNext m_g88_i0) 0 = [0]) ∧
    (delays (zeroNext m_g88_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g89_i1) 0 = [0]) ∧
    (delays (zeroNext m_g89_i2) 0 = [0]) ∧
    (delays (zeroNext m_g93_i0) 0 = [0]) ∧
    (delays (zeroNext m_g93_i1) 0 = [0]) ∧
    (delays (zeroNext m_g94_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g94_i1) 0 = [0]) ∧
    (delays (zeroNext m_g97_i0) 0 = [0]) ∧
    (delays (zeroNext m_g97_i1) 0 = [0]) ∧
    (delays (zeroNext m_g98_i0) 0 = [0]) ∧
    (delays (zeroNext m_g98_i1) 0 = [0]) ∧
    (delays (zeroNext m_g98_i2) 0 = [0]) ∧
    (delays (zeroNext m_g101_i0) 0 = [0]) ∧
    (delays (zeroNext m_g101_i1) 0 = [0]) ∧
    (delays (zeroNext m_g106_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g106_i1) 0 = [0]) ∧
    (delays (zeroNext m_g106_i2) 0 = [0]) ∧
    (delays (zeroNext m_g107_i0) 0 = [0]) ∧
    (delays (zeroNext m_g107_i1) 0 = [0]) ∧
    (delays (zeroNext m_g108_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g108_i1) 0 = [0]) ∧
    (delays (zeroNext m_g109_i0) 0 = [0]) ∧
    (delays (zeroNext m_g109_i2) 0 = [0]) ∧
    (delays (zeroNext m_g109_i1) 0 = [0]) ∧
    (delays (zeroNext m_g109_i3) 0 = [0]) ∧
    (delays (zeroNext m_g117_i0) 0 = [0]) ∧
    (delays (zeroNext m_g117_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g118_i0) 0 = [0]) ∧
    (delays (zeroNext m_g118_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g120_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g120_i1) 0 = [0]) ∧
    (delays (zeroNext m_g121_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g121_i1) 0 = [0]) ∧
    (delays (zeroNext m_g125_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g125_i1) 0 = [0]) ∧
    (delays (zeroNext m_g125_i4) 0 = [0]) ∧
    (delays (zeroNext m_g125_i2) 0 = [0]) ∧
    (delays (zeroNext m_g125_i3) 0 = [0,1]) ∧
    (delays (zeroNext m_g127_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g127_i1) 0 = [0]) ∧
    (delays (zeroNext m_g128_i0) 0 = [0]) ∧
    (delays (zeroNext m_g128_i1) 0 = [0]) ∧
    (delays (zeroNext m_g131_i4) 0 = [0]) ∧
    (delays (zeroNext m_g131_i5) 0 = [0]) ∧
    (delays (zeroNext m_g138_i0) 0 = [0]) ∧
    (delays (zeroNext m_g138_i1) 0 = [0]) ∧
    (delays (zeroNext m_g139_i0) 0 = [0,1,2,3]) ∧
    (delays (zeroNext m_g139_i29) 0 = [0]) ∧
    (delays (zeroNext m_g139_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g139_i13) 0 = [0]) ∧
    (delays (zeroNext m_g139_i20) 0 = [0]) ∧
    (delays (zeroNext m_g139_i30) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g139_i3) 0 = [0]) ∧
    (delays (zeroNext m_g139_i23) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g139_i4) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g139_i10) 0 = [0]) ∧
    (delays (zeroNext m_g139_i5) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g139_i31) 0 = [0]) ∧
    (delays (zeroNext m_g139_i6) 0 = [0,1,2,3]) ∧
    (delays (zeroNext m_g139_i7) 0 = [0]) ∧
    (delays (zeroNext m_g139_i24) 0 = [0]) ∧
    (delays (zeroNext m_g139_i26) 0 = [0]) ∧
    (delays (zeroNext m_g139_i9) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g139_i27) 0 = [0]) ∧
    (delays (zeroNext m_g139_i14) 0 = [0]) ∧
    (delays (zeroNext m_g139_i21) 0 = [0]) ∧
    (delays (zeroNext m_g140_i0) 0 = [0]) ∧
    (delays (zeroNext m_g140_i1) 0 = [0]) ∧
    (delays (zeroNext m_g141_i0) 0 = [0]) ∧
    (delays (zeroNext m_g141_i1) 0 = [0]) ∧
    (delays (zeroNext m_g142_i0) 0 = [0]) ∧
    (delays (zeroNext m_g142_i1) 0 = [0]) ∧
    (delays (zeroNext m_g146_i0) 0 = [0]) ∧
    (delays (zeroNext m_g146_i2) 0 = [0]) ∧
    (delays (zeroNext m_g146_i1) 0 = [0]) ∧
    (delays (zeroNext m_g146_i4) 0 = [0]) ∧
    (delays (zeroNext m_g146_i3) 0 = [0]) ∧
    (delays (zeroNext m_g146_i5) 0 = [0]) ∧
    (delays (zeroNext m_g150_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g150_i1) 0 = [0]) ∧
    (delays (zeroNext m_g167_i0) 0 = [0]) ∧
    (delays (zeroNext m_g167_i1) 0 = [0]) ∧
    (delays (zeroNext m_g173_i0) 0 = [0]) ∧
    (delays (zeroNext m_g173_i1) 0 = [0]) ∧
    (delays (zeroNext m_g173_i2) 0 = [0]) ∧
    (delays (zeroNext m_g176_i0) 0 = [0]) ∧
    (delays (zeroNext m_g176_i1) 0 = [0]) ∧
    (delays (zeroNext m_g177_i0) 0 = [0]) ∧
    (delays (zeroNext m_g177_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g177_i2) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g177_i6) 0 = [0,1]) ∧
    (delays (zeroNext m_g177_i4) 0 = [0]) ∧
    (delays (zeroNext m_g177_i7) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g177_i13) 0 = [0]) ∧
    (delays (zeroNext m_g177_i5) 0 = [0]) ∧
    (delays (zeroNext m_g177_i8) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g177_i10) 0 = [0]) ∧
    (delays (zeroNext m_g177_i15) 0 = [0]) ∧
    (delays (zeroNext m_g188_i2) 0 = [0]) ∧
    (delays (zeroNext m_g188_i3) 0 = [0]) ∧
    (delays (zeroNext m_g191_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g191_i1) 0 = [0]) ∧
    (delays (zeroNext m_g191_i2) 0 = [0]) ∧
    (delays (zeroNext m_g191_i3) 0 = [0]) ∧
    (delays (zeroNext m_g192_i0) 0 = [0,1,2,3]) ∧
    (delays (zeroNext m_g192_i19) 0 = [0]) ∧
    (delays (zeroNext m_g192_i1) 0 = [0]) ∧
    (delays (zeroNext m_g192_i6) 0 = [0]) ∧
    (delays (zeroNext m_g192_i17) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g192_i11) 0 = [0]) ∧
    (delays (zeroNext m_g192_i25) 0 = [0,1,2,3]) ∧
    (delays (zeroNext m_g192_i3) 0 = [0]) ∧
    (delays (zeroNext m_g192_i15) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g192_i24) 0 = [0]) ∧
    (delays (zeroNext m_g192_i4) 0 = [0]) ∧
    (delays (zeroNext m_g192_i22) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g192_i5) 0 = [0]) ∧
    (delays (zeroNext m_g192_i23) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g192_i7) 0 = [0]) ∧
    (delays (zeroNext m_g192_i16) 0 = [0]) ∧
    (delays (zeroNext m_g192_i9) 0 = [0]) ∧
    (delays (zeroNext m_g192_i20) 0 = [0]) ∧
    (delays (zeroNext m_g195_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g195_i3) 0 = [0]) ∧
    (delays (zeroNext m_g195_i1) 0 = [0]) ∧
    (delays (zeroNext m_g195_i2) 0 = [0]) ∧
    (delays (zeroNext m_g200_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g200_i3) 0 = [0]) ∧
    (delays (zeroNext m_g200_i1) 0 = [0]) ∧
    (delays (zeroNext m_g200_i2) 0 = [0,1]) ∧
    (delays (zeroNext m_g201_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g201_i1) 0 = [0]) ∧
    (delays (zeroNext m_g203_i0) 0 = [0]) ∧
    (delays (zeroNext m_g203_i2) 0 = [0]) ∧
    (delays (zeroNext m_g203_i1) 0 = [0]) ∧
    (delays (zeroNext m_g203_i3) 0 = [0]) ∧
    (delays (zeroNext m_g204_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g204_i4) 0 = [0,1]) ∧
    (delays (zeroNext m_g204_i2) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g204_i5) 0 = [0,1]) ∧
    (delays (zeroNext m_g204_i3) 0 = [0,1]) ∧
    (delays (zeroNext m_g204_i6) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g205_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g205_i1) 0 = [0]) ∧
    (delays (zeroNext m_g205_i2) 0 = [0]) ∧
    (delays (zeroNext m_g205_i3) 0 = [0]) ∧
    (delays (zeroNext m_g206_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g206_i1) 0 = [0]) ∧
    (delays (zeroNext m_g211_i0) 0 = [0]) ∧
    (delays (zeroNext m_g211_i1) 0 = [0]) ∧
    (delays (zeroNext m_g217_i0) 0 = [0]) ∧
    (delays (zeroNext m_g217_i1) 0 = [0]) ∧
    (delays (zeroNext m_g218_i0) 0 = [0]) ∧
    (delays (zeroNext m_g218_i1) 0 = [0]) ∧
    (delays (zeroNext m_g226_i0) 0 = [0]) ∧
    (delays (zeroNext m_g226_i1) 0 = [0]) ∧
    (delays (zeroNext m_g231_i0) 0 = [0]) ∧
    (delays (zeroNext m_g231_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g232_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g232_i1) 0 = [0]) ∧
    (delays (zeroNext m_g236_i0) 0 = [0]) ∧
    (delays (zeroNext m_g236_i3) 0 = [0,1]) ∧
    (delays (zeroNext m_g236_i1) 0 = [0]) ∧
    (delays (zeroNext m_g236_i4) 0 = [0]) ∧
    (delays (zeroNext m_g236_i2) 0 = [0,1]) ∧
    (delays (zeroNext m_g236_i5) 0 = [0]) ∧
    (delays (zeroNext m_g237_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g237_i1) 0 = [0]) ∧
    (delays (zeroNext m_g238_i0) 0 = [0]) ∧
    (delays (zeroNext m_g238_i3) 0 = [0]) ∧
    (delays (zeroNext m_g238_i1) 0 = [0]) ∧
    (delays (zeroNext m_g238_i2) 0 = [0]) ∧
    (delays (zeroNext m_g246_i0) 0 = [0]) ∧
    (delays (zeroNext m_g246_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g252_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g252_i1) 0 = [0]) ∧
    (delays (zeroNext m_g255_i0) 0 = [0]) ∧
    (delays (zeroNext m_g255_i1) 0 = [0]) ∧
    (delays (zeroNext m_g259_i0) 0 = [0]) ∧
    (delays (zeroNext m_g259_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g260_i0) 0 = [0]) ∧
    (delays (zeroNext m_g260_i1) 0 = [0]) ∧
    (delays (zeroNext m_g265_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g265_i3) 0 = [0,1]) ∧
    (delays (zeroNext m_g265_i1) 0 = [0]) ∧
    (delays (zeroNext m_g265_i9) 0 = [0]) ∧
    (delays (zeroNext m_g265_i11) 0 = [0,1]) ∧
    (delays (zeroNext m_g265_i2) 0 = [0]) ∧
    (delays (zeroNext m_g265_i12) 0 = [0]) ∧
    (delays (zeroNext m_g265_i13) 0 = [0,1]) ∧
    (delays (zeroNext m_g265_i4) 0 = [0,1]) ∧
    (delays (zeroNext m_g265_i6) 0 = [0,1]) ∧
    (delays (zeroNext m_g265_i5) 0 = [0]) ∧
    (delays (zeroNext m_g265_i7) 0 = [0,1]) ∧
    (delays (zeroNext m_g265_i14) 0 = [0]) ∧
    (delays (zeroNext m_g265_i8) 0 = [0]) ∧
    (delays (zeroNext m_g265_i10) 0 = [0,1]) ∧
    (delays (zeroNext m_g267_i0) 0 = [0]) ∧
    (delays (zeroNext m_g267_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g271_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g271_i1) 0 = [0]) ∧
    (delays (zeroNext m_g276_i0) 0 = [0]) ∧
    (delays (zeroNext m_g276_i1) 0 = [0]) ∧
    (delays (zeroNext m_g289_i0) 0 = [0]) ∧
    (delays (zeroNext m_g289_i1) 0 = [0]) ∧
    (delays (zeroNext m_g297_i3) 0 = [0]) ∧
    (delays (zeroNext m_g297_i4) 0 = [0]) ∧
    (delays (zeroNext m_g297_i6) 0 = [0]) ∧
    (delays (zeroNext m_g297_i7) 0 = [0]) ∧
    (delays (zeroNext m_g303_i0) 0 = [0]) ∧
    (delays (zeroNext m_g303_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g313_i1) 0 = [0]) ∧
    (delays (zeroNext m_g313_i2) 0 = [0,1]) ∧
    (delays (zeroNext m_g315_i0) 0 = [0]) ∧
    (delays (zeroNext m_g315_i3) 0 = [0]) ∧
    (delays (zeroNext m_g315_i1) 0 = [0]) ∧
    (delays (zeroNext m_g315_i2) 0 = [0]) ∧
    (delays (zeroNext m_g317_i0) 0 = [0]) ∧
    (delays (zeroNext m_g317_i1) 0 = [0]) ∧
    (delays (zeroNext m_g318_i0) 0 = [0]) ∧
    (delays (zeroNext m_g318_i1) 0 = [0]) ∧
    (delays (zeroNext m_g320_i0) 0 = [0]) ∧
    (delays (zeroNext m_g320_i1) 0 = [0]) ∧
    (delays (zeroNext m_g322_i0) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g322_i2) 0 = [0]) ∧
    (delays (zeroNext m_g322_i1) 0 = [0]) ∧
    (delays (zeroNext m_g322_i3) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g326_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g326_i1) 0 = [0]) ∧
    (delays (zeroNext m_g328_i0) 0 = [0]) ∧
    (delays (zeroNext m_g328_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g328_i2) 0 = [0]) ∧
    (delays (zeroNext m_g328_i3) 0 = [0,1]) ∧
    (delays (zeroNext m_g333_i2) 0 = [0]) ∧
    (delays (zeroNext m_g333_i3) 0 = [0]) ∧
    (delays (zeroNext m_g344_i0) 0 = [0]) ∧
    (delays (zeroNext m_g344_i1) 0 = [0]) ∧
    (delays (zeroNext m_g354_i0) 0 = [0]) ∧
    (delays (zeroNext m_g354_i3) 0 = [0]) ∧
    (delays (zeroNext m_g354_i4) 0 = [0]) ∧
    (delays (zeroNext m_g354_i8) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g356_i0) 0 = [0]) ∧
    (delays (zeroNext m_g356_i1) 0 = [0,1]) ∧
    (delays (zeroNext m_g361_i0) 0 = [0,1]) ∧
    (delays (zeroNext m_g361_i1) 0 = [0]) ∧
    (delays (zeroNext m_g363_i0) 0 = [0]) ∧
    (delays (zeroNext m_g363_i1) 0 = [0,1,2]) ∧
    (delays (zeroNext m_g368_i1) 0 = [0]) ∧
    (delays (zeroNext m_g368_i2) 0 = [0]) ∧
    (delays (zeroNext m_g369_i1) 0 = [0]) ∧
    (delays (zeroNext m_g369_i4) 0 = [0]) ∧
    (delays (zeroNext m_g370_i0) 0 = [0]) ∧
    (delays (zeroNext m_g370_i1) 0 = [0]) ∧
    (delays (zeroNext m_g395_i2) 0 = [0]) ∧
    (delays (zeroNext m_g395_i3) 0 = [0]) ∧
    (delays (zeroNext m_g421_i0) 0 = [0]) ∧
    (delays (zeroNext m_g421_i2) 0 = [0]) ∧
    (delays (zeroNext m_g421_i4) 0 = [0]) ∧
    (delays (zeroNext m_g421_i1) 0 = [0]) ∧
    (delays (zeroNext m_g421_i5) 0 = [0]) ∧
    (delays (zeroNext m_g421_i3) 0 = [0]) ∧
    (delays (zeroNext m_g421_i7) 0 = [0]) ∧
    (delays (zeroNext m_g452_i0) 0 = [0]) ∧
    (delays (zeroNext m_g452_i1) 0 = [0]) ∧
    (delays (zeroNext m_g455_i1) 0 = [0]) ∧
    (delays (zeroNext m_g455_i2) 0 = [0]) ∧
    (delays (zeroNext m_g462_i1) 0 = [0]) ∧
    (delays (zeroNext m_g462_i2) 0 = [0]) ∧
    (delays (zeroNext m_g491_i1) 0 = [0]) ∧
    (delays (zeroNext m_g491_i2) 0 = [0,1])

theorem allDelaySets : AllDelaySets := by
  exact And.intro delaySet_g6_i0 (And.intro delaySet_g6_i4 (And.intro delaySet_g6_i3 (And.intro delaySet_g6_i5 (And.intro delaySet_g7_i1 (And.intro delaySet_g7_i16 (And.intro delaySet_g7_i9 (And.intro delaySet_g7_i13 (And.intro delaySet_g7_i3 (And.intro delaySet_g7_i10 (And.intro delaySet_g7_i4 (And.intro delaySet_g7_i5 (And.intro delaySet_g7_i6 (And.intro delaySet_g7_i14 (And.intro delaySet_g7_i8 (And.intro delaySet_g7_i18 (And.intro delaySet_g9_i0 (And.intro delaySet_g9_i1 (And.intro delaySet_g12_i0 (And.intro delaySet_g12_i1 (And.intro delaySet_g12_i2 (And.intro delaySet_g13_i2 (And.intro delaySet_g13_i3 (And.intro delaySet_g20_i0 (And.intro delaySet_g20_i1 (And.intro delaySet_g23_i0 (And.intro delaySet_g23_i1 (And.intro delaySet_g23_i2 (And.intro delaySet_g28_i0 (And.intro delaySet_g28_i1 (And.intro delaySet_g31_i0 (And.intro delaySet_g31_i3 (And.intro delaySet_g31_i1 (And.intro delaySet_g31_i19 (And.intro delaySet_g31_i2 (And.intro delaySet_g31_i6 (And.intro delaySet_g31_i24 (And.intro delaySet_g31_i5 (And.intro delaySet_g31_i18 (And.intro delaySet_g31_i16 (And.intro delaySet_g31_i17 (And.intro delaySet_g31_i10 (And.intro delaySet_g31_i23 (And.intro delaySet_g31_i11 (And.intro delaySet_g31_i15 (And.intro delaySet_g31_i20 (And.intro delaySet_g31_i21 (And.intro delaySet_g32_i0 (And.intro delaySet_g32_i1 (And.intro delaySet_g35_i0 (And.intro delaySet_g35_i1 (And.intro delaySet_g37_i0 (And.intro delaySet_g37_i3 (And.intro delaySet_g38_i0 (And.intro delaySet_g38_i1 (And.intro delaySet_g38_i2 (And.intro delaySet_g39_i0 (And.intro delaySet_g39_i1 (And.intro delaySet_g40_i0 (And.intro delaySet_g40_i1 (And.intro delaySet_g46_i0 (And.intro delaySet_g46_i1 (And.intro delaySet_g49_i0 (And.intro delaySet_g49_i1 (And.intro delaySet_g52_i0 (And.intro delaySet_g52_i1 (And.intro delaySet_g52_i2 (And.intro delaySet_g52_i3 (And.intro delaySet_g55_i0 (And.intro delaySet_g55_i1 (And.intro delaySet_g59_i0 (And.intro delaySet_g59_i1 (And.intro delaySet_g61_i0 (And.intro delaySet_g61_i2 (And.intro delaySet_g62_i0 (And.intro delaySet_g62_i1 (And.intro delaySet_g66_i0 (And.intro delaySet_g66_i1 (And.intro delaySet_g68_i0 (And.intro delaySet_g68_i1 (And.intro delaySet_g70_i27 (And.intro delaySet_g70_i31 (And.intro delaySet_g70_i1 (And.intro delaySet_g70_i10 (And.intro delaySet_g70_i2 (And.intro delaySet_g70_i34 (And.intro delaySet_g70_i5 (And.intro delaySet_g70_i42 (And.intro delaySet_g70_i3 (And.intro delaySet_g70_i28 (And.intro delaySet_g70_i30 (And.intro delaySet_g70_i4 (And.intro delaySet_g70_i21 (And.intro delaySet_g70_i6 (And.intro delaySet_g70_i26 (And.intro delaySet_g70_i50 (And.intro delaySet_g70_i7 (And.intro delaySet_g70_i8 (And.intro delaySet_g70_i13 (And.intro delaySet_g70_i47 (And.intro delaySet_g70_i48 (And.intro delaySet_g70_i49 (And.intro delaySet_g70_i11 (And.intro delaySet_g70_i37 (And.intro delaySet_g70_i12 (And.intro delaySet_g70_i20 (And.intro delaySet_g70_i18 (And.intro delaySet_g70_i22 (And.intro delaySet_g70_i25 (And.intro delaySet_g70_i43 (And.intro delaySet_g70_i29 (And.intro delaySet_g70_i46 (And.intro delaySet_g70_i32 (And.intro delaySet_g70_i44 (And.intro delaySet_g70_i38 (And.intro delaySet_g70_i51 (And.intro delaySet_g70_i35 (And.intro delaySet_g70_i36 (And.intro delaySet_g70_i39 (And.intro delaySet_g73_i0 (And.intro delaySet_g73_i1 (And.intro delaySet_g76_i0 (And.intro delaySet_g76_i1 (And.intro delaySet_g88_i0 (And.intro delaySet_g88_i1 (And.intro delaySet_g89_i1 (And.intro delaySet_g89_i2 (And.intro delaySet_g93_i0 (And.intro delaySet_g93_i1 (And.intro delaySet_g94_i0 (And.intro delaySet_g94_i1 (And.intro delaySet_g97_i0 (And.intro delaySet_g97_i1 (And.intro delaySet_g98_i0 (And.intro delaySet_g98_i1 (And.intro delaySet_g98_i2 (And.intro delaySet_g101_i0 (And.intro delaySet_g101_i1 (And.intro delaySet_g106_i0 (And.intro delaySet_g106_i1 (And.intro delaySet_g106_i2 (And.intro delaySet_g107_i0 (And.intro delaySet_g107_i1 (And.intro delaySet_g108_i0 (And.intro delaySet_g108_i1 (And.intro delaySet_g109_i0 (And.intro delaySet_g109_i2 (And.intro delaySet_g109_i1 (And.intro delaySet_g109_i3 (And.intro delaySet_g117_i0 (And.intro delaySet_g117_i1 (And.intro delaySet_g118_i0 (And.intro delaySet_g118_i1 (And.intro delaySet_g120_i0 (And.intro delaySet_g120_i1 (And.intro delaySet_g121_i0 (And.intro delaySet_g121_i1 (And.intro delaySet_g125_i0 (And.intro delaySet_g125_i1 (And.intro delaySet_g125_i4 (And.intro delaySet_g125_i2 (And.intro delaySet_g125_i3 (And.intro delaySet_g127_i0 (And.intro delaySet_g127_i1 (And.intro delaySet_g128_i0 (And.intro delaySet_g128_i1 (And.intro delaySet_g131_i4 (And.intro delaySet_g131_i5 (And.intro delaySet_g138_i0 (And.intro delaySet_g138_i1 (And.intro delaySet_g139_i0 (And.intro delaySet_g139_i29 (And.intro delaySet_g139_i1 (And.intro delaySet_g139_i13 (And.intro delaySet_g139_i20 (And.intro delaySet_g139_i30 (And.intro delaySet_g139_i3 (And.intro delaySet_g139_i23 (And.intro delaySet_g139_i4 (And.intro delaySet_g139_i10 (And.intro delaySet_g139_i5 (And.intro delaySet_g139_i31 (And.intro delaySet_g139_i6 (And.intro delaySet_g139_i7 (And.intro delaySet_g139_i24 (And.intro delaySet_g139_i26 (And.intro delaySet_g139_i9 (And.intro delaySet_g139_i27 (And.intro delaySet_g139_i14 (And.intro delaySet_g139_i21 (And.intro delaySet_g140_i0 (And.intro delaySet_g140_i1 (And.intro delaySet_g141_i0 (And.intro delaySet_g141_i1 (And.intro delaySet_g142_i0 (And.intro delaySet_g142_i1 (And.intro delaySet_g146_i0 (And.intro delaySet_g146_i2 (And.intro delaySet_g146_i1 (And.intro delaySet_g146_i4 (And.intro delaySet_g146_i3 (And.intro delaySet_g146_i5 (And.intro delaySet_g150_i0 (And.intro delaySet_g150_i1 (And.intro delaySet_g167_i0 (And.intro delaySet_g167_i1 (And.intro delaySet_g173_i0 (And.intro delaySet_g173_i1 (And.intro delaySet_g173_i2 (And.intro delaySet_g176_i0 (And.intro delaySet_g176_i1 (And.intro delaySet_g177_i0 (And.intro delaySet_g177_i1 (And.intro delaySet_g177_i2 (And.intro delaySet_g177_i6 (And.intro delaySet_g177_i4 (And.intro delaySet_g177_i7 (And.intro delaySet_g177_i13 (And.intro delaySet_g177_i5 (And.intro delaySet_g177_i8 (And.intro delaySet_g177_i10 (And.intro delaySet_g177_i15 (And.intro delaySet_g188_i2 (And.intro delaySet_g188_i3 (And.intro delaySet_g191_i0 (And.intro delaySet_g191_i1 (And.intro delaySet_g191_i2 (And.intro delaySet_g191_i3 (And.intro delaySet_g192_i0 (And.intro delaySet_g192_i19 (And.intro delaySet_g192_i1 (And.intro delaySet_g192_i6 (And.intro delaySet_g192_i17 (And.intro delaySet_g192_i11 (And.intro delaySet_g192_i25 (And.intro delaySet_g192_i3 (And.intro delaySet_g192_i15 (And.intro delaySet_g192_i24 (And.intro delaySet_g192_i4 (And.intro delaySet_g192_i22 (And.intro delaySet_g192_i5 (And.intro delaySet_g192_i23 (And.intro delaySet_g192_i7 (And.intro delaySet_g192_i16 (And.intro delaySet_g192_i9 (And.intro delaySet_g192_i20 (And.intro delaySet_g195_i0 (And.intro delaySet_g195_i3 (And.intro delaySet_g195_i1 (And.intro delaySet_g195_i2 (And.intro delaySet_g200_i0 (And.intro delaySet_g200_i3 (And.intro delaySet_g200_i1 (And.intro delaySet_g200_i2 (And.intro delaySet_g201_i0 (And.intro delaySet_g201_i1 (And.intro delaySet_g203_i0 (And.intro delaySet_g203_i2 (And.intro delaySet_g203_i1 (And.intro delaySet_g203_i3 (And.intro delaySet_g204_i0 (And.intro delaySet_g204_i4 (And.intro delaySet_g204_i2 (And.intro delaySet_g204_i5 (And.intro delaySet_g204_i3 (And.intro delaySet_g204_i6 (And.intro delaySet_g205_i0 (And.intro delaySet_g205_i1 (And.intro delaySet_g205_i2 (And.intro delaySet_g205_i3 (And.intro delaySet_g206_i0 (And.intro delaySet_g206_i1 (And.intro delaySet_g211_i0 (And.intro delaySet_g211_i1 (And.intro delaySet_g217_i0 (And.intro delaySet_g217_i1 (And.intro delaySet_g218_i0 (And.intro delaySet_g218_i1 (And.intro delaySet_g226_i0 (And.intro delaySet_g226_i1 (And.intro delaySet_g231_i0 (And.intro delaySet_g231_i1 (And.intro delaySet_g232_i0 (And.intro delaySet_g232_i1 (And.intro delaySet_g236_i0 (And.intro delaySet_g236_i3 (And.intro delaySet_g236_i1 (And.intro delaySet_g236_i4 (And.intro delaySet_g236_i2 (And.intro delaySet_g236_i5 (And.intro delaySet_g237_i0 (And.intro delaySet_g237_i1 (And.intro delaySet_g238_i0 (And.intro delaySet_g238_i3 (And.intro delaySet_g238_i1 (And.intro delaySet_g238_i2 (And.intro delaySet_g246_i0 (And.intro delaySet_g246_i1 (And.intro delaySet_g252_i0 (And.intro delaySet_g252_i1 (And.intro delaySet_g255_i0 (And.intro delaySet_g255_i1 (And.intro delaySet_g259_i0 (And.intro delaySet_g259_i1 (And.intro delaySet_g260_i0 (And.intro delaySet_g260_i1 (And.intro delaySet_g265_i0 (And.intro delaySet_g265_i3 (And.intro delaySet_g265_i1 (And.intro delaySet_g265_i9 (And.intro delaySet_g265_i11 (And.intro delaySet_g265_i2 (And.intro delaySet_g265_i12 (And.intro delaySet_g265_i13 (And.intro delaySet_g265_i4 (And.intro delaySet_g265_i6 (And.intro delaySet_g265_i5 (And.intro delaySet_g265_i7 (And.intro delaySet_g265_i14 (And.intro delaySet_g265_i8 (And.intro delaySet_g265_i10 (And.intro delaySet_g267_i0 (And.intro delaySet_g267_i1 (And.intro delaySet_g271_i0 (And.intro delaySet_g271_i1 (And.intro delaySet_g276_i0 (And.intro delaySet_g276_i1 (And.intro delaySet_g289_i0 (And.intro delaySet_g289_i1 (And.intro delaySet_g297_i3 (And.intro delaySet_g297_i4 (And.intro delaySet_g297_i6 (And.intro delaySet_g297_i7 (And.intro delaySet_g303_i0 (And.intro delaySet_g303_i1 (And.intro delaySet_g313_i1 (And.intro delaySet_g313_i2 (And.intro delaySet_g315_i0 (And.intro delaySet_g315_i3 (And.intro delaySet_g315_i1 (And.intro delaySet_g315_i2 (And.intro delaySet_g317_i0 (And.intro delaySet_g317_i1 (And.intro delaySet_g318_i0 (And.intro delaySet_g318_i1 (And.intro delaySet_g320_i0 (And.intro delaySet_g320_i1 (And.intro delaySet_g322_i0 (And.intro delaySet_g322_i2 (And.intro delaySet_g322_i1 (And.intro delaySet_g322_i3 (And.intro delaySet_g326_i0 (And.intro delaySet_g326_i1 (And.intro delaySet_g328_i0 (And.intro delaySet_g328_i1 (And.intro delaySet_g328_i2 (And.intro delaySet_g328_i3 (And.intro delaySet_g333_i2 (And.intro delaySet_g333_i3 (And.intro delaySet_g344_i0 (And.intro delaySet_g344_i1 (And.intro delaySet_g354_i0 (And.intro delaySet_g354_i3 (And.intro delaySet_g354_i4 (And.intro delaySet_g354_i8 (And.intro delaySet_g356_i0 (And.intro delaySet_g356_i1 (And.intro delaySet_g361_i0 (And.intro delaySet_g361_i1 (And.intro delaySet_g363_i0 (And.intro delaySet_g363_i1 (And.intro delaySet_g368_i1 (And.intro delaySet_g368_i2 (And.intro delaySet_g369_i1 (And.intro delaySet_g369_i4 (And.intro delaySet_g370_i0 (And.intro delaySet_g370_i1 (And.intro delaySet_g395_i2 (And.intro delaySet_g395_i3 (And.intro delaySet_g421_i0 (And.intro delaySet_g421_i2 (And.intro delaySet_g421_i4 (And.intro delaySet_g421_i1 (And.intro delaySet_g421_i5 (And.intro delaySet_g421_i3 (And.intro delaySet_g421_i7 (And.intro delaySet_g452_i0 (And.intro delaySet_g452_i1 (And.intro delaySet_g455_i1 (And.intro delaySet_g455_i2 (And.intro delaySet_g462_i1 (And.intro delaySet_g462_i2 (And.intro delaySet_g491_i1 (delaySet_g491_i2)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def WeightedForestOffsets : Prop :=
    ((-5 : Int) + (rootMaxDelay m_g6_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g6_i4 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g6_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g6_i5 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g7_i16 : Int) ≤ (0 : Int) + (rootMaxDelay m_g7_i1 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g7_i13 : Int) ≤ (0 : Int) + (rootMaxDelay m_g7_i9 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g7_i10 : Int) ≤ (0 : Int) + (rootMaxDelay m_g7_i3 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g7_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g7_i5 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g7_i6 : Int) ≤ (0 : Int) + (rootMaxDelay m_g7_i14 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g7_i18 : Int) ≤ (0 : Int) + (rootMaxDelay m_g7_i8 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g9_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g9_i0 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g12_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g12_i1 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g12_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g12_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g13_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g13_i2 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g20_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g20_i0 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g23_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g23_i1 : Int)) ∧
    ((-1883 : Int) + (rootMaxDelay m_g23_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g23_i1 : Int)) ∧
    ((-19 : Int) + (rootMaxDelay m_g28_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g28_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g31_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i3 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g31_i19 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i1 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g31_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i6 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g31_i24 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i6 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g31_i18 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i5 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g31_i16 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i17 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g31_i10 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i23 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g31_i11 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i15 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g31_i20 : Int) ≤ (0 : Int) + (rootMaxDelay m_g31_i21 : Int)) ∧
    ((-37 : Int) + (rootMaxDelay m_g32_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g32_i1 : Int)) ∧
    ((-2 : Int) + (rootMaxDelay m_g35_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g35_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g37_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g37_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g38_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g38_i2 : Int)) ∧
    ((-10 : Int) + (rootMaxDelay m_g38_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g38_i2 : Int)) ∧
    ((-7 : Int) + (rootMaxDelay m_g39_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g39_i0 : Int)) ∧
    ((-33 : Int) + (rootMaxDelay m_g40_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g40_i1 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g46_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g46_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g49_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g49_i1 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g52_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g52_i0 : Int)) ∧
    ((-9 : Int) + (rootMaxDelay m_g52_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g52_i0 : Int)) ∧
    ((-9 : Int) + (rootMaxDelay m_g52_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g52_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g55_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g55_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g59_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g59_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g61_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g61_i0 : Int)) ∧
    ((-20 : Int) + (rootMaxDelay m_g62_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g62_i0 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g66_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g66_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g68_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g68_i0 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g70_i31 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i27 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g70_i10 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i1 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i34 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i2 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g70_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i42 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i30 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i28 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i30 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g70_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i21 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i6 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i26 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i50 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i26 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i7 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i8 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g70_i13 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i47 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g70_i49 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i48 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g70_i11 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i37 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i12 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i20 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i22 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i18 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i25 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i43 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g70_i29 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i46 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g70_i32 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i44 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i51 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i38 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i35 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i36 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g70_i39 : Int) ≤ (0 : Int) + (rootMaxDelay m_g70_i36 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g73_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g73_i1 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g76_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g76_i1 : Int)) ∧
    ((-29 : Int) + (rootMaxDelay m_g88_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g88_i1 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g89_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g89_i1 : Int)) ∧
    ((-1 : Int) + (rootMaxDelay m_g93_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g93_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g94_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g94_i0 : Int)) ∧
    ((-2 : Int) + (rootMaxDelay m_g97_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g97_i0 : Int)) ∧
    ((-9 : Int) + (rootMaxDelay m_g98_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g98_i2 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g98_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g98_i2 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g101_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g101_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g106_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g106_i0 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g106_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g106_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g107_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g107_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g108_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g108_i0 : Int)) ∧
    ((-19 : Int) + (rootMaxDelay m_g109_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g109_i0 : Int)) ∧
    ((-19 : Int) + (rootMaxDelay m_g109_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g109_i1 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g117_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g117_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g118_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g118_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g120_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g120_i0 : Int)) ∧
    ((-8 : Int) + (rootMaxDelay m_g121_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g121_i0 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g125_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g125_i4 : Int)) ∧
    ((-1 : Int) + (rootMaxDelay m_g125_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g125_i4 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g125_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g125_i2 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g127_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g127_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g128_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g128_i0 : Int)) ∧
    ((-1 : Int) + (rootMaxDelay m_g131_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g131_i4 : Int)) ∧
    ((-8 : Int) + (rootMaxDelay m_g138_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g138_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i29 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i13 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i30 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i20 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i23 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i3 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i10 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i31 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i6 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i7 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g139_i26 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i24 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g139_i9 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i27 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g139_i14 : Int) ≤ (0 : Int) + (rootMaxDelay m_g139_i21 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g140_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g140_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g141_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g141_i0 : Int)) ∧
    ((-35 : Int) + (rootMaxDelay m_g142_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g142_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g146_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g146_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g146_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g146_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g146_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g146_i3 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g150_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g150_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g167_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g167_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g173_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g173_i0 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g173_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g173_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g176_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g176_i1 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g177_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g177_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g177_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g177_i6 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g177_i7 : Int) ≤ (0 : Int) + (rootMaxDelay m_g177_i4 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g177_i13 : Int) ≤ (0 : Int) + (rootMaxDelay m_g177_i4 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g177_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g177_i8 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g177_i10 : Int) ≤ (0 : Int) + (rootMaxDelay m_g177_i15 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g188_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g188_i2 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g191_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g191_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g191_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g191_i2 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g192_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i19 : Int)) ∧
    ((-15 : Int) + (rootMaxDelay m_g192_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i6 : Int)) ∧
    ((-20 : Int) + (rootMaxDelay m_g192_i17 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i6 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g192_i25 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i11 : Int)) ∧
    ((-24 : Int) + (rootMaxDelay m_g192_i15 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i3 : Int)) ∧
    ((-19 : Int) + (rootMaxDelay m_g192_i24 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i3 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g192_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i22 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g192_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i23 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g192_i7 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i16 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g192_i20 : Int) ≤ (0 : Int) + (rootMaxDelay m_g192_i9 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g195_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g195_i3 : Int)) ∧
    ((-2 : Int) + (rootMaxDelay m_g195_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g195_i2 : Int)) ∧
    ((-1007 : Int) + (rootMaxDelay m_g200_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g200_i0 : Int)) ∧
    ((-1009 : Int) + (rootMaxDelay m_g200_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g200_i2 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g201_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g201_i1 : Int)) ∧
    ((-13 : Int) + (rootMaxDelay m_g203_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g203_i2 : Int)) ∧
    ((-13 : Int) + (rootMaxDelay m_g203_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g203_i1 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g204_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g204_i4 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g204_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g204_i5 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g204_i6 : Int) ≤ (0 : Int) + (rootMaxDelay m_g204_i3 : Int)) ∧
    ((-10 : Int) + (rootMaxDelay m_g205_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g205_i2 : Int)) ∧
    ((-7 : Int) + (rootMaxDelay m_g205_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g205_i2 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g205_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g205_i2 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g206_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g206_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g211_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g211_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g217_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g217_i0 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g218_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g218_i0 : Int)) ∧
    ((-12 : Int) + (rootMaxDelay m_g226_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g226_i1 : Int)) ∧
    ((-14 : Int) + (rootMaxDelay m_g231_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g231_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g232_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g232_i0 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g236_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g236_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g236_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g236_i1 : Int)) ∧
    ((-2 : Int) + (rootMaxDelay m_g236_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g236_i5 : Int)) ∧
    ((-29 : Int) + (rootMaxDelay m_g237_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g237_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g238_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g238_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g238_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g238_i1 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g246_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g246_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g252_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g252_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g255_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g255_i0 : Int)) ∧
    ((-1 : Int) + (rootMaxDelay m_g259_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g259_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g260_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g260_i0 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g265_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i0 : Int)) ∧
    ((-2 : Int) + (rootMaxDelay m_g265_i9 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i1 : Int)) ∧
    ((-2 : Int) + (rootMaxDelay m_g265_i11 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i1 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g265_i12 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i2 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g265_i13 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i2 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g265_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i6 : Int)) ∧
    ((-2 : Int) + (rootMaxDelay m_g265_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i7 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g265_i14 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i7 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g265_i10 : Int) ≤ (0 : Int) + (rootMaxDelay m_g265_i8 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g267_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g267_i1 : Int)) ∧
    ((-14 : Int) + (rootMaxDelay m_g271_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g271_i1 : Int)) ∧
    ((-1 : Int) + (rootMaxDelay m_g276_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g276_i0 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g289_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g289_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g297_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g297_i3 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g297_i7 : Int) ≤ (0 : Int) + (rootMaxDelay m_g297_i6 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g303_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g303_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g313_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g313_i2 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g315_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g315_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g315_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g315_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g317_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g317_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g318_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g318_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g320_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g320_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g322_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g322_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g322_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g322_i3 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g326_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g326_i0 : Int)) ∧
    ((-24 : Int) + (rootMaxDelay m_g328_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g328_i0 : Int)) ∧
    ((-26 : Int) + (rootMaxDelay m_g328_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g328_i2 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g333_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g333_i2 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g344_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g344_i0 : Int)) ∧
    ((-3 : Int) + (rootMaxDelay m_g354_i0 : Int) ≤ (0 : Int) + (rootMaxDelay m_g354_i3 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g354_i8 : Int) ≤ (0 : Int) + (rootMaxDelay m_g354_i4 : Int)) ∧
    ((-309 : Int) + (rootMaxDelay m_g356_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g356_i0 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g361_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g361_i0 : Int)) ∧
    ((-5 : Int) + (rootMaxDelay m_g363_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g363_i0 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g368_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g368_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g369_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g369_i1 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g370_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g370_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g395_i3 : Int) ≤ (0 : Int) + (rootMaxDelay m_g395_i2 : Int)) ∧
    ((-4 : Int) + (rootMaxDelay m_g421_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g421_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g421_i4 : Int) ≤ (0 : Int) + (rootMaxDelay m_g421_i0 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g421_i5 : Int) ≤ (0 : Int) + (rootMaxDelay m_g421_i1 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g421_i7 : Int) ≤ (0 : Int) + (rootMaxDelay m_g421_i3 : Int)) ∧
    ((-8 : Int) + (rootMaxDelay m_g452_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g452_i0 : Int)) ∧
    ((-6 : Int) + (rootMaxDelay m_g455_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g455_i2 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g462_i2 : Int) ≤ (0 : Int) + (rootMaxDelay m_g462_i1 : Int)) ∧
    ((0 : Int) + (rootMaxDelay m_g491_i1 : Int) ≤ (0 : Int) + (rootMaxDelay m_g491_i2 : Int))

theorem weightedForestOffsets : WeightedForestOffsets := by
  exact And.intro weightedOffset_g6_i0 (And.intro weightedOffset_g6_i3 (And.intro weightedOffset_g7_i16 (And.intro weightedOffset_g7_i13 (And.intro weightedOffset_g7_i10 (And.intro weightedOffset_g7_i4 (And.intro weightedOffset_g7_i6 (And.intro weightedOffset_g7_i18 (And.intro weightedOffset_g9_i1 (And.intro weightedOffset_g12_i0 (And.intro weightedOffset_g12_i2 (And.intro weightedOffset_g13_i3 (And.intro weightedOffset_g20_i1 (And.intro weightedOffset_g23_i0 (And.intro weightedOffset_g23_i2 (And.intro weightedOffset_g28_i1 (And.intro weightedOffset_g31_i0 (And.intro weightedOffset_g31_i19 (And.intro weightedOffset_g31_i2 (And.intro weightedOffset_g31_i24 (And.intro weightedOffset_g31_i18 (And.intro weightedOffset_g31_i16 (And.intro weightedOffset_g31_i10 (And.intro weightedOffset_g31_i11 (And.intro weightedOffset_g31_i20 (And.intro weightedOffset_g32_i0 (And.intro weightedOffset_g35_i1 (And.intro weightedOffset_g37_i3 (And.intro weightedOffset_g38_i0 (And.intro weightedOffset_g38_i1 (And.intro weightedOffset_g39_i1 (And.intro weightedOffset_g40_i0 (And.intro weightedOffset_g46_i0 (And.intro weightedOffset_g49_i0 (And.intro weightedOffset_g52_i1 (And.intro weightedOffset_g52_i2 (And.intro weightedOffset_g52_i3 (And.intro weightedOffset_g55_i1 (And.intro weightedOffset_g59_i0 (And.intro weightedOffset_g61_i2 (And.intro weightedOffset_g62_i1 (And.intro weightedOffset_g66_i1 (And.intro weightedOffset_g68_i1 (And.intro weightedOffset_g70_i31 (And.intro weightedOffset_g70_i10 (And.intro weightedOffset_g70_i34 (And.intro weightedOffset_g70_i5 (And.intro weightedOffset_g70_i3 (And.intro weightedOffset_g70_i28 (And.intro weightedOffset_g70_i4 (And.intro weightedOffset_g70_i6 (And.intro weightedOffset_g70_i50 (And.intro weightedOffset_g70_i7 (And.intro weightedOffset_g70_i13 (And.intro weightedOffset_g70_i49 (And.intro weightedOffset_g70_i11 (And.intro weightedOffset_g70_i12 (And.intro weightedOffset_g70_i22 (And.intro weightedOffset_g70_i25 (And.intro weightedOffset_g70_i29 (And.intro weightedOffset_g70_i32 (And.intro weightedOffset_g70_i51 (And.intro weightedOffset_g70_i35 (And.intro weightedOffset_g70_i39 (And.intro weightedOffset_g73_i0 (And.intro weightedOffset_g76_i0 (And.intro weightedOffset_g88_i0 (And.intro weightedOffset_g89_i2 (And.intro weightedOffset_g93_i0 (And.intro weightedOffset_g94_i1 (And.intro weightedOffset_g97_i1 (And.intro weightedOffset_g98_i0 (And.intro weightedOffset_g98_i1 (And.intro weightedOffset_g101_i1 (And.intro weightedOffset_g106_i1 (And.intro weightedOffset_g106_i2 (And.intro weightedOffset_g107_i1 (And.intro weightedOffset_g108_i1 (And.intro weightedOffset_g109_i2 (And.intro weightedOffset_g109_i3 (And.intro weightedOffset_g117_i1 (And.intro weightedOffset_g118_i0 (And.intro weightedOffset_g120_i1 (And.intro weightedOffset_g121_i1 (And.intro weightedOffset_g125_i0 (And.intro weightedOffset_g125_i1 (And.intro weightedOffset_g125_i3 (And.intro weightedOffset_g127_i1 (And.intro weightedOffset_g128_i1 (And.intro weightedOffset_g131_i5 (And.intro weightedOffset_g138_i1 (And.intro weightedOffset_g139_i0 (And.intro weightedOffset_g139_i1 (And.intro weightedOffset_g139_i30 (And.intro weightedOffset_g139_i23 (And.intro weightedOffset_g139_i4 (And.intro weightedOffset_g139_i5 (And.intro weightedOffset_g139_i6 (And.intro weightedOffset_g139_i26 (And.intro weightedOffset_g139_i9 (And.intro weightedOffset_g139_i14 (And.intro weightedOffset_g140_i0 (And.intro weightedOffset_g141_i1 (And.intro weightedOffset_g142_i1 (And.intro weightedOffset_g146_i2 (And.intro weightedOffset_g146_i4 (And.intro weightedOffset_g146_i5 (And.intro weightedOffset_g150_i0 (And.intro weightedOffset_g167_i1 (And.intro weightedOffset_g173_i1 (And.intro weightedOffset_g173_i2 (And.intro weightedOffset_g176_i0 (And.intro weightedOffset_g177_i1 (And.intro weightedOffset_g177_i2 (And.intro weightedOffset_g177_i7 (And.intro weightedOffset_g177_i13 (And.intro weightedOffset_g177_i5 (And.intro weightedOffset_g177_i10 (And.intro weightedOffset_g188_i3 (And.intro weightedOffset_g191_i0 (And.intro weightedOffset_g191_i3 (And.intro weightedOffset_g192_i0 (And.intro weightedOffset_g192_i1 (And.intro weightedOffset_g192_i17 (And.intro weightedOffset_g192_i25 (And.intro weightedOffset_g192_i15 (And.intro weightedOffset_g192_i24 (And.intro weightedOffset_g192_i4 (And.intro weightedOffset_g192_i5 (And.intro weightedOffset_g192_i7 (And.intro weightedOffset_g192_i20 (And.intro weightedOffset_g195_i0 (And.intro weightedOffset_g195_i1 (And.intro weightedOffset_g200_i3 (And.intro weightedOffset_g200_i1 (And.intro weightedOffset_g201_i0 (And.intro weightedOffset_g203_i0 (And.intro weightedOffset_g203_i3 (And.intro weightedOffset_g204_i0 (And.intro weightedOffset_g204_i2 (And.intro weightedOffset_g204_i6 (And.intro weightedOffset_g205_i0 (And.intro weightedOffset_g205_i1 (And.intro weightedOffset_g205_i3 (And.intro weightedOffset_g206_i1 (And.intro weightedOffset_g211_i1 (And.intro weightedOffset_g217_i1 (And.intro weightedOffset_g218_i1 (And.intro weightedOffset_g226_i0 (And.intro weightedOffset_g231_i1 (And.intro weightedOffset_g232_i1 (And.intro weightedOffset_g236_i3 (And.intro weightedOffset_g236_i4 (And.intro weightedOffset_g236_i2 (And.intro weightedOffset_g237_i1 (And.intro weightedOffset_g238_i3 (And.intro weightedOffset_g238_i2 (And.intro weightedOffset_g246_i1 (And.intro weightedOffset_g252_i1 (And.intro weightedOffset_g255_i1 (And.intro weightedOffset_g259_i1 (And.intro weightedOffset_g260_i1 (And.intro weightedOffset_g265_i3 (And.intro weightedOffset_g265_i9 (And.intro weightedOffset_g265_i11 (And.intro weightedOffset_g265_i12 (And.intro weightedOffset_g265_i13 (And.intro weightedOffset_g265_i4 (And.intro weightedOffset_g265_i5 (And.intro weightedOffset_g265_i14 (And.intro weightedOffset_g265_i10 (And.intro weightedOffset_g267_i0 (And.intro weightedOffset_g271_i0 (And.intro weightedOffset_g276_i1 (And.intro weightedOffset_g289_i0 (And.intro weightedOffset_g297_i4 (And.intro weightedOffset_g297_i7 (And.intro weightedOffset_g303_i0 (And.intro weightedOffset_g313_i1 (And.intro weightedOffset_g315_i3 (And.intro weightedOffset_g315_i2 (And.intro weightedOffset_g317_i1 (And.intro weightedOffset_g318_i1 (And.intro weightedOffset_g320_i1 (And.intro weightedOffset_g322_i2 (And.intro weightedOffset_g322_i1 (And.intro weightedOffset_g326_i1 (And.intro weightedOffset_g328_i1 (And.intro weightedOffset_g328_i3 (And.intro weightedOffset_g333_i3 (And.intro weightedOffset_g344_i1 (And.intro weightedOffset_g354_i0 (And.intro weightedOffset_g354_i8 (And.intro weightedOffset_g356_i1 (And.intro weightedOffset_g361_i1 (And.intro weightedOffset_g363_i1 (And.intro weightedOffset_g368_i2 (And.intro weightedOffset_g369_i4 (And.intro weightedOffset_g370_i1 (And.intro weightedOffset_g395_i3 (And.intro weightedOffset_g421_i2 (And.intro weightedOffset_g421_i4 (And.intro weightedOffset_g421_i5 (And.intro weightedOffset_g421_i7 (And.intro weightedOffset_g452_i1 (And.intro weightedOffset_g455_i1 (And.intro weightedOffset_g462_i2 (weightedOffset_g491_i1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem weightedForestSourceAudit : AllDelaySets ∧ WeightedForestOffsets := by
  exact ⟨allDelaySets, weightedForestOffsets⟩

#print axioms weightedForestSourceAudit

end BB6.RosterMerge
