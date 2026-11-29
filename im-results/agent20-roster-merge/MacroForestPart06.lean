import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G177_0_6
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1LA_0RA---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G177_0_6

namespace G177_8_0
def cert : Certificate := ⟨"1RB---_1LC0RF_0RA0LD_1LE1RB_1RB0LF_0LC0RA", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---", false, true, 3, 8, 2, 16, [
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
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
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
  some ⟨0, [165,165,66,66,134,134,134,134,132,132,66,66,66,66,66,66,165,165,66,66,101,101,101,101,132,132,66,66,66,66,66,66 ]⟩,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 0 root (by decide) (by decide) h
end G177_8_0

namespace G177_3_11
def cert : Certificate := ⟨"1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---", "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", false, false, 0, 0, 2, 16, [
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
end G177_3_11

namespace G177_14_3
def cert : Certificate := ⟨"1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---", "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66 ]⟩,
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
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [165,165,132,132,33,33,33,33,66,66,66,66,33,33,33,33,165,165,132,132,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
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
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G177_14_3

namespace G177_4_0
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_1LA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---", false, false, 0, 0, 2, 16, [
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
end G177_4_0

def group177 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---", "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_1LA---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1LA_0RA---", "1RB---_1LC0RF_0RA0LD_1LE1RB_1RB0LF_0LC0RA", "1RB---_1LC0RF_0RA0LD_1LE1RB_1RF0LF_0LC0RA", "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", "1RB1LC_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---", "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---", "1RB0LB_0LC0RE_0RE0LD_1LA1RF_1RF---_1LC0RB"]
    ["1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1LA_0RA---", "1RB---_1LC0RF_0RA0LD_1LE1RB_1RF0LF_0LC0RA", "1RB1LC_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", "1RB1LC_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---", "1RB0LB_0LC0RE_0RE0LD_1LA1RF_1RF---_1LC0RB"]
    [⟨G177_0_6.cert.first, G177_0_6.cert.second, G177_0_6.WeightedTransfer⟩,
     ⟨G177_8_0.cert.first, G177_8_0.cert.second, G177_8_0.WeightedTransfer⟩,
     ⟨G177_3_11.cert.first, G177_3_11.cert.second, G177_3_11.WeightedTransfer⟩,
     ⟨G177_14_3.cert.first, G177_14_3.cert.second, G177_14_3.WeightedTransfer⟩,
     ⟨G177_4_0.cert.first, G177_4_0.cert.second, G177_4_0.WeightedTransfer⟩] (by decide)

namespace G178_0_1
def cert : Certificate := ⟨"1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA", "1RB0LB_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G178_0_1

def group178 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA", "1RB0LB_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"]
    ["1RB0LB_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"]
    [⟨G178_0_1.cert.first, G178_0_1.cert.second, G178_0_1.WeightedTransfer⟩] (by decide)

namespace G179_1_0
def cert : Certificate := ⟨"1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RE", "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB", false, false, 0, 0, 2, 16, [
  some ⟨0, [66,66,66,66,68,68,66,66,134,134,134,134,68,68,66,66,66,66,66,66,68,68,66,66,99,99,99,99,68,68,66,66 ]⟩,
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
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [67,67,67,67,66,66,66,66,66,66,66,66,134,134,134,134,67,67,67,67,66,66,66,66,66,66,66,66,99,99,99,99 ]⟩,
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
end G179_1_0

namespace G179_2_0
def cert : Certificate := ⟨"1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RF1RB_---0RE", "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB", false, false, 0, 0, 2, 16, [
  some ⟨0, [66,66,66,66,68,68,66,66,134,134,134,134,68,68,66,66,66,66,66,66,68,68,66,66,99,99,99,99,68,68,66,66 ]⟩,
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
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [67,67,67,67,66,66,66,66,66,66,66,66,134,134,134,134,67,67,67,67,66,66,66,66,66,66,66,66,99,99,99,99 ]⟩,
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
end G179_2_0

namespace G179_3_0
def cert : Certificate := ⟨"1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---1LB", "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB", false, false, 0, 0, 2, 16, [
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G179_3_0

namespace G179_4_0
def cert : Certificate := ⟨"1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---0RE", "1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB", false, false, 0, 0, 2, 16, [
  some ⟨0, [66,66,66,66,68,68,66,66,134,134,134,134,68,68,66,66,66,66,66,66,68,68,66,66,99,99,99,99,68,68,66,66 ]⟩,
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
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [99,99,99,99,66,66,66,66,66,66,66,66,134,134,134,134,99,99,99,99,66,66,66,66,66,66,66,66,99,99,99,99 ]⟩,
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
end G179_4_0

def group179 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB", "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RE", "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RF1RB_---0RE", "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---1LB", "1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---0RE", "1RB1LC_1LA1RD_1LA0LA_0LF0RE_0RD1RB_---0RA"]
    ["1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB", "1RB1LC_1LA1RD_1LA0LA_0LF0RE_0RD1RB_---0RA"]
    [⟨G179_1_0.cert.first, G179_1_0.cert.second, G179_1_0.WeightedTransfer⟩,
     ⟨G179_2_0.cert.first, G179_2_0.cert.second, G179_2_0.WeightedTransfer⟩,
     ⟨G179_3_0.cert.first, G179_3_0.cert.second, G179_3_0.WeightedTransfer⟩,
     ⟨G179_4_0.cert.first, G179_4_0.cert.second, G179_4_0.WeightedTransfer⟩] (by decide)

namespace G182_0_1
def cert : Certificate := ⟨"1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RD---", false, false, 0, 0, 2, 16, [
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
end G182_0_1

def group182 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RD---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RC---"]
    ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RD---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RC---"]
    [⟨G182_0_1.cert.first, G182_0_1.cert.second, G182_0_1.WeightedTransfer⟩] (by decide)

namespace G185_0_2
def cert : Certificate := ⟨"1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LB---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G185_0_2

namespace G185_1_0
def cert : Certificate := ⟨"1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LC---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G185_1_0

def group185 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LC---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LB---", "1RB0RE_0LC0RF_0RA1RD_1LE---_0LF0LE_1RC0LA"]
    ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1LB---", "1RB0RE_0LC0RF_0RA1RD_1LE---_0LF0LE_1RC0LA"]
    [⟨G185_0_2.cert.first, G185_0_2.cert.second, G185_0_2.WeightedTransfer⟩,
     ⟨G185_1_0.cert.first, G185_1_0.cert.second, G185_1_0.WeightedTransfer⟩] (by decide)

namespace G188_0_1
def cert : Certificate := ⟨"1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RA---", false, false, 0, 0, 2, 16, [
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
end G188_0_1

namespace G188_2_0
def cert : Certificate := ⟨"1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RB---", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---", false, false, 0, 0, 2, 16, [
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
end G188_2_0

def group188 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RA---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RB---", "1RB---_0RC0RB_1LD0RE_0LE1LA_1LF0LB_0RD0LC"]
    ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RA---", "1RB---_0RC0RB_1LD0RE_0LE1LA_1LF0LB_0RD0LC"]
    [⟨G188_0_1.cert.first, G188_0_1.cert.second, G188_0_1.WeightedTransfer⟩,
     ⟨G188_2_0.cert.first, G188_2_0.cert.second, G188_2_0.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
