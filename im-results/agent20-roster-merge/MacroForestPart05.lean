import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G131_1_0
def cert : Certificate := ⟨"1RB1RC_1LA0LE_1RD1RC_1LB0RA_---0LF_1RD1LF", "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G131_1_0

namespace G131_3_2
def cert : Certificate := ⟨"1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_0LA1LC", "1RB0LC_1LC0RE_0LA1LD_1LA1LD_---0RF_1LA1RF", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G131_3_2

namespace G131_4_0
def cert : Certificate := ⟨"1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_1LB1LC", "1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF", false, true, 2, 3, 2, 16, [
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
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩,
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
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩,
  some ⟨0, [68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33 ]⟩,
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
end G131_4_0

def group131 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF", "1RB1RC_1LA0LE_1RD1RC_1LB0RA_---0LF_1RD1LF", "1RB0LC_1LC0RE_0LA1LD_1LA1LD_---0RF_1LA1RF", "1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_0LA1LC", "1RB0LF_1LC0RD_1LA1LC_---0RE_1LA1RE_1LB1LC"]
    ["1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF", "1RB0LC_1LC0RE_0LA1LD_1LA1LD_---0RF_1LA1RF"]
    [⟨G131_1_0.cert.first, G131_1_0.cert.second, G131_1_0.WeightedTransfer⟩,
     ⟨G131_3_2.cert.first, G131_3_2.cert.second, G131_3_2.WeightedTransfer⟩,
     ⟨G131_4_0.cert.first, G131_4_0.cert.second, G131_4_0.WeightedTransfer⟩] (by decide)

namespace G133_0_1
def cert : Certificate := ⟨"1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA", "1RB0LE_1LB1RC_1RF1RD_1LA0RA_1LC1LD_---1RA", false, false, 0, 0, 2, 16, [
  some ⟨0, [68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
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
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G133_0_1

def group133 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA", "1RB0LE_1LB1RC_1RF1RD_1LA0RA_1LC1LD_---1RA"]
    ["1RB0LE_1LB1RC_1RF1RD_1LA0RA_1LC1LD_---1RA"]
    [⟨G133_0_1.cert.first, G133_0_1.cert.second, G133_0_1.WeightedTransfer⟩] (by decide)

namespace G135_1_0
def cert : Certificate := ⟨"1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA0LF_0LC---", "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66 ]⟩,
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
end G135_1_0

def group135 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---", "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA0LF_0LC---"]
    ["1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---"]
    [⟨G135_1_0.cert.first, G135_1_0.cert.second, G135_1_0.WeightedTransfer⟩] (by decide)

namespace G139_2_15
def cert : Certificate := ⟨"1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LB---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---", false, false, 0, 0, 2, 16, [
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
end G139_2_15

namespace G139_18_3
def cert : Certificate := ⟨"1RB0LE_1LC0RE_0RC0LD_1LA---_0LF0RA_0RA1LC", "1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---", false, true, 2, 9, 2, 16, [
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
  none,
  none,
  none,
  none,
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  some ⟨0, [101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 0 root (by decide) (by decide) h
end G139_18_3

namespace G139_21_11
def cert : Certificate := ⟨"1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LD_0LD1RB", "1RB---_1LC0RD_1RE0LD_0RE0LB_0LB1RF_0LF0RA", false, false, 17, 18, 2, 16, [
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
  some ⟨0, [33,33,33,33,101,99,66,66,33,33,33,33,101,99,66,66,33,33,33,33,101,99,66,66,33,33,33,33,101,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [101,99,66,66,33,33,33,33,101,99,66,66,33,33,33,33,101,99,66,66,33,33,33,33,101,99,66,66,33,33,33,33 ]⟩,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G139_21_11

namespace G139_7_31
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LC---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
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
end G139_7_31

namespace G139_20_7
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LD---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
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
end G139_20_7

def group139 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LB---", "1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LD---", "1RB0LE_1LC0RE_0RC0LD_1LA---_0LF0RE_0RA1LC", "1RB0LD_0LC1RE_1LA0RD_0RB0LD_0LE0RF_1RC---", "1RB---_1LC0RD_1RE0LD_0RE0LB_0LB1RF_0LF0RA", "1RB---_1RC0LF_1LD0RF_0RB0LE_1LB1LA_0LD0RB", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LC---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LD---", "1RB---_1LC0RD_1RE0LD_0RE0LD_0LB1RF_0LF0RA", "1RB0LE_1LC0RE_0RC0LD_1LA---_0LF0RA_0RA1LC", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LC---", "1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LD_0LD1RB", "1RB---_1RC0LF_1LD0RF_0RB0LE_1LB1LA_0LD0RF", "1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LE_0LD1RB", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LC---"]
    ["1RB0LD_0LC1RE_1LA0RD_0RB0LC_0LE0RF_1RC---", "1RB0LE_1LC0RE_0RC0LD_1LA---_0LF0RE_0RA1LC", "1RB0LD_0LC1RE_1LA0RD_0RB0LD_0LE0RF_1RC---", "1RB---_1LC0RD_1RE0LD_0RE0LB_0LB1RF_0LF0RA", "1RB---_1RC0LF_1LD0RF_0RB0LE_1LB1LA_0LD0RB", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LC---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LD---", "1RB---_1LC0RD_1RE0LD_0RE0LD_0LB1RF_0LF0RA", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LB---", "1RB---_1RC0LF_1LD0RF_0RB0LE_1LB1LA_0LD0RF", "1RB0LE_0LB0RC_1RD---_1LA0RE_0RF0LE_0LD1RB", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LC---"]
    [⟨G139_2_15.cert.first, G139_2_15.cert.second, G139_2_15.WeightedTransfer⟩,
     ⟨G139_18_3.cert.first, G139_18_3.cert.second, G139_18_3.WeightedTransfer⟩,
     ⟨G139_21_11.cert.first, G139_21_11.cert.second, G139_21_11.WeightedTransfer⟩,
     ⟨G139_7_31.cert.first, G139_7_31.cert.second, G139_7_31.WeightedTransfer⟩,
     ⟨G139_20_7.cert.first, G139_20_7.cert.second, G139_20_7.WeightedTransfer⟩] (by decide)

namespace G146_0_3
def cert : Certificate := ⟨"1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA", "1RB0LA_0RC1LF_0RD1LC_1LD0LE_1RB1LF_---1LA", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33 ]⟩,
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G146_0_3

namespace G146_1_0
def cert : Certificate := ⟨"1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF", "1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA", false, false, 1, 1, 2, 16, [
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  some ⟨0, [66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33 ]⟩,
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
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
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
end G146_1_0

def group146 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA", "1RB1LE_0RC1LE_0RD0LA_1LD0LA_---1LF_1RB0LF", "1RB0LA_0RC1LF_0RD1LC_1LD0LE_1RB1LF_---1LA"]
    ["1RB0LA_0RC1LF_0RD1LC_1LD0LE_1RB1LF_---1LA"]
    [⟨G146_0_3.cert.first, G146_0_3.cert.second, G146_0_3.WeightedTransfer⟩,
     ⟨G146_1_0.cert.first, G146_1_0.cert.second, G146_1_0.WeightedTransfer⟩] (by decide)

namespace G154_0_1
def cert : Certificate := ⟨"1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB", "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LB", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G154_0_1

def group154 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB", "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LB"]
    ["1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LB"]
    [⟨G154_0_1.cert.first, G154_0_1.cert.second, G154_0_1.WeightedTransfer⟩] (by decide)

namespace G162_2_0
def cert : Certificate := ⟨"1RB0LF_1RC0RB_0RD0RA_1RE1LE_1LF---_1LA1LF", "1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33 ]⟩,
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G162_2_0

namespace G162_3_1
def cert : Certificate := ⟨"1RB0RA_0RC0RF_1RD1LD_1LE---_1LF1LE_1RA0LE", "1RB0RA_0RC0RF_1RD0LC_1LE---_1LF1LE_1RA0LE", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33 ]⟩,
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G162_3_1

def group162 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF", "1RB0RA_0RC0RF_1RD0LC_1LE---_1LF1LE_1RA0LE", "1RB0LF_1RC0RB_0RD0RA_1RE1LE_1LF---_1LA1LF", "1RB0RA_0RC0RF_1RD1LD_1LE---_1LF1LE_1RA0LE"]
    ["1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF", "1RB0RA_0RC0RF_1RD0LC_1LE---_1LF1LE_1RA0LE"]
    [⟨G162_2_0.cert.first, G162_2_0.cert.second, G162_2_0.WeightedTransfer⟩,
     ⟨G162_3_1.cert.first, G162_3_1.cert.second, G162_3_1.WeightedTransfer⟩] (by decide)

namespace G172_1_0
def cert : Certificate := ⟨"1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RC---", "1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF", false, false, 0, 0, 2, 16, [
  some ⟨0, [68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G172_1_0

def group172 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RC---", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LA---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LC---"]
    ["1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LA---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LC---"]
    [⟨G172_1_0.cert.first, G172_1_0.cert.second, G172_1_0.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
