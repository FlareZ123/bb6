import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G192_11_3
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RD---", "1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD", false, true, 25, 44, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G192_11_3

namespace G192_10_12
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G192_10_12

namespace G192_9_13
def cert : Certificate := ⟨"1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LC_0RE---", "1RB1RF_1LC0LA_1RE0LD_0RE0LB_1LF0RA_0RD---", false, false, 17, 18, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G192_9_13

namespace G192_2_14
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G192_2_14

namespace G192_19_6
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RD---", "1RB---_1LC0LA_1RF0LD_0LE0RC_0RC0LB_1LE0RD", false, true, 25, 40, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G192_19_6

namespace G192_8_22
def cert : Certificate := ⟨"1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---", "1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB", false, false, 0, 3, 2, 16, [
  none,
  none,
  none,
  some ⟨0, [99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  some ⟨0, [68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 3 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 3 2 root (by decide) (by decide) h
end G192_8_22

def group192 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RD---", "1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD", "1RB---_1LC0LA_1RF0LD_0LE0RC_0RC0LB_1LE0RD", "1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---", "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LC_0RE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LA---", "1RB1RF_1LC0LA_1RE0LD_0RE0LB_1LF0RA_0RD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LA---", "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LE_0RE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_1LF0RA_0RD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RD---", "1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LE---", "1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB", "1RB0LF_0LC---_0LA0RD_1RE0LC_1LA0RC_1LD1LB"]
    ["1RB---_1LC0LA_1RF0LD_0LE0RD_0RC0LB_1LE0RD", "1RB---_1LC0LA_1RF0LD_0LE0RC_0RC0LB_1LE0RD", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LA---", "1RB1RF_1LC0LA_1RE0LD_0RE0LB_1LF0RA_0RD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LA---", "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB0LE_0RE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_1LF0RA_0RD---", "1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LE---", "1RB0LF_0LC---_0LA0RD_1RE0RF_1LA0RC_1LD1LB", "1RB0LF_0LC---_0LA0RD_1RE0LC_1LA0RC_1LD1LB"]
    [⟨G192_11_3.cert.first, G192_11_3.cert.second, G192_11_3.WeightedTransfer⟩,
     ⟨G192_10_12.cert.first, G192_10_12.cert.second, G192_10_12.WeightedTransfer⟩,
     ⟨G192_9_13.cert.first, G192_9_13.cert.second, G192_9_13.WeightedTransfer⟩,
     ⟨G192_2_14.cert.first, G192_2_14.cert.second, G192_2_14.WeightedTransfer⟩,
     ⟨G192_19_6.cert.first, G192_19_6.cert.second, G192_19_6.WeightedTransfer⟩,
     ⟨G192_8_22.cert.first, G192_8_22.cert.second, G192_8_22.WeightedTransfer⟩] (by decide)

namespace G196_0_1
def cert : Certificate := ⟨"1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G196_0_1

def group196 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LB---"]
    ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LB---"]
    [⟨G196_0_1.cert.first, G196_0_1.cert.second, G196_0_1.WeightedTransfer⟩] (by decide)

namespace G203_2_1
def cert : Certificate := ⟨"1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB", "1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,99,99,33,33,33,33,66,66,99,99,33,33,33,33,66,66,99,99,33,33,33,33,66,66,99,99 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G203_2_1

def group203 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE", "1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB"]
    ["1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE"]
    [⟨G203_2_1.cert.first, G203_2_1.cert.second, G203_2_1.WeightedTransfer⟩] (by decide)

namespace G214_1_0
def cert : Certificate := ⟨"1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0RC", "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G214_1_0

def group214 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF", "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0RC"]
    ["1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF"]
    [⟨G214_1_0.cert.first, G214_1_0.cert.second, G214_1_0.WeightedTransfer⟩] (by decide)

namespace G222_2_1
def cert : Certificate := ⟨"1RB1RD_0LC1RA_1RA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_1RA1LC_1RA1LE_1RF0LD_---0RE", false, false, 0, 0, 2, 16, [
  some ⟨0, [66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G222_2_1

def group222 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_1RA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RD_0LC1RA_1RA1LC_1RA1LE_1RF0LD_---0RE"]
    ["1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_1RA1LC_1RA1LE_1RF0LD_---0RE"]
    [⟨G222_2_1.cert.first, G222_2_1.cert.second, G222_2_1.WeightedTransfer⟩] (by decide)

namespace G226_2_1
def cert : Certificate := ⟨"1RB---_1LB0LC_0LD0RA_0LE1RA_0RF0LC_1RE1RC", "1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---", false, true, 0, 12, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G226_2_1

def group226 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---", "1RB---_1LB0LC_0LD0RA_0LE1RA_0RF0LC_1RE1RC"]
    ["1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---"]
    [⟨G226_2_1.cert.first, G226_2_1.cert.second, G226_2_1.WeightedTransfer⟩] (by decide)

namespace G233_1_0
def cert : Certificate := ⟨"1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LE---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,70,70,66,66,33,33,33,33,70,70,66,66,33,33,33,33,70,70,66,66,33,33,33,33,70,70,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G233_1_0

namespace G233_3_0
def cert : Certificate := ⟨"1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RC---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G233_3_0

def group233 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LE---", "1RB0LC_0RC0RB_1LD0RF_0RD1LE_0LF---_1LA0LB", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RC---"]
    ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---", "1RB0LC_0RC0RB_1LD0RF_0RD1LE_0LF---_1LA0LB"]
    [⟨G233_1_0.cert.first, G233_1_0.cert.second, G233_1_0.WeightedTransfer⟩,
     ⟨G233_3_0.cert.first, G233_3_0.cert.second, G233_3_0.WeightedTransfer⟩] (by decide)

namespace G236_5_0
def cert : Certificate := ⟨"1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G236_5_0

def group236 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC", "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC"]
    ["1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC", "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB"]
    [⟨G236_5_0.cert.first, G236_5_0.cert.second, G236_5_0.WeightedTransfer⟩] (by decide)

namespace G238_1_0
def cert : Certificate := ⟨"1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC", "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G238_1_0

def group238 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC", "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC"]
    ["1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC"]
    [⟨G238_1_0.cert.first, G238_1_0.cert.second, G238_1_0.WeightedTransfer⟩] (by decide)

namespace G243_0_1
def cert : Certificate := ⟨"1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD", "1RB0RA_1LC0RD_---1RD_1LF1LE_1RE0LD_1RA1LB", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G243_0_1

namespace G243_2_0
def cert : Certificate := ⟨"1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RF0LD", "1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G243_2_0

def group243 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD", "1RB0RA_1LC0RD_---1RD_1LF1LE_1RE0LD_1RA1LB", "1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RF0LD", "1RB0RA_1LC0RD_---0LD_1LE0LF_1RA1LB_0LF1RB"]
    ["1RB0RA_1LC0RD_---1RD_1LF1LE_1RE0LD_1RA1LB", "1RB0RA_1LC0RD_---0LD_1LE0LF_1RA1LB_0LF1RB"]
    [⟨G243_0_1.cert.first, G243_0_1.cert.second, G243_0_1.WeightedTransfer⟩,
     ⟨G243_2_0.cert.first, G243_2_0.cert.second, G243_2_0.WeightedTransfer⟩] (by decide)

namespace G248_1_0
def cert : Certificate := ⟨"1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---0RA", "1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G248_1_0

def group248 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB", "1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---0RA"]
    ["1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB"]
    [⟨G248_1_0.cert.first, G248_1_0.cert.second, G248_1_0.WeightedTransfer⟩] (by decide)

namespace G263_0_1
def cert : Certificate := ⟨"1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB", "1RB0RB_1LB0LC_1RD1LC_1RE0RA_1RF1RA_---0LA", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G263_0_1

def group263 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB", "1RB0RB_1LB0LC_1RD1LC_1RE0RA_1RF1RA_---0LA"]
    ["1RB0RB_1LB0LC_1RD1LC_1RE0RA_1RF1RA_---0LA"]
    [⟨G263_0_1.cert.first, G263_0_1.cert.second, G263_0_1.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
