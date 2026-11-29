import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G75_2_3
def cert : Certificate := ⟨"1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF", "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35 ]⟩,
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
end G75_2_3

namespace G75_0_7
def cert : Certificate := ⟨"1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", "1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35 ]⟩,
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G75_0_7

namespace G75_13_0
def cert : Certificate := ⟨"1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA1LD_---0LC", "1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35 ]⟩,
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
end G75_13_0

def group75 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", "1RB1RA_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC", "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF", "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF", "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF", "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA1LD_1RD0LF", "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF", "1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF", "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF", "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1RD0LF", "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF", "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF", "1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA1LD_---0LC", "1RB0RD_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC", "1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA1LD_---0LC"]
    ["1RB1RA_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC", "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF", "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF", "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA1LD_1RD0LF", "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF", "1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF", "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF", "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1RD0LF", "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF", "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF", "1RB0RD_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC", "1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA1LD_---0LC"]
    [⟨G75_2_3.cert.first, G75_2_3.cert.second, G75_2_3.WeightedTransfer⟩,
     ⟨G75_0_7.cert.first, G75_0_7.cert.second, G75_0_7.WeightedTransfer⟩,
     ⟨G75_13_0.cert.first, G75_13_0.cert.second, G75_13_0.WeightedTransfer⟩] (by decide)

namespace G79_1_0
def cert : Certificate := ⟨"1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_1RF0RD", "1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,167,99,33,33,33,33,66,66,167,99,33,33,33,33,66,66,167,99,33,33,33,33,66,66,167,99 ]⟩,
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
end G79_1_0

def group79 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD", "1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_1RF0RD"]
    ["1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD"]
    [⟨G79_1_0.cert.first, G79_1_0.cert.second, G79_1_0.WeightedTransfer⟩] (by decide)

namespace G86_1_0
def cert : Certificate := ⟨"1RB1RF_1LC1LF_---1LD_1LE0RA_1LF1LB_1RD0LD", "1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33 ]⟩,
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
end G86_1_0

def group86 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD", "1RB1RF_1LC1LF_---1LD_1LE0RA_1LF1LB_1RD0LD"]
    ["1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD"]
    [⟨G86_1_0.cert.first, G86_1_0.cert.second, G86_1_0.WeightedTransfer⟩] (by decide)

namespace G89_0_1
def cert : Certificate := ⟨"1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RE---", false, false, 0, 0, 2, 16, [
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
end G89_0_1

def group89 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RE---"]
    ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1RE---"]
    [⟨G89_0_1.cert.first, G89_0_1.cert.second, G89_0_1.WeightedTransfer⟩] (by decide)

namespace G95_1_0
def cert : Certificate := ⟨"1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LE", "1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,35,35,66,66,33,33,33,33,35,35,66,66,33,33,33,33,35,35,66,66,33,33,33,33,35,35,66,66 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G95_1_0

def group95 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC", "1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LE", "1RB0RA_1RC0RE_1RD1LF_1LB---_1RA0LF_1LE1LF"]
    ["1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC", "1RB0RA_1RC0RE_1RD1LF_1LB---_1RA0LF_1LE1LF"]
    [⟨G95_1_0.cert.first, G95_1_0.cert.second, G95_1_0.WeightedTransfer⟩] (by decide)

namespace G103_1_0
def cert : Certificate := ⟨"1RB1LA_1RC0RE_1LD0LA_---1LC_1LC1RF_1RC1RE", "1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE", false, false, 0, 0, 2, 16, [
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G103_1_0

def group103 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE", "1RB1LA_1RC0RE_1LD0LA_---1LC_1LC1RF_1RC1RE"]
    ["1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE"]
    [⟨G103_1_0.cert.first, G103_1_0.cert.second, G103_1_0.WeightedTransfer⟩] (by decide)

namespace G105_1_0
def cert : Certificate := ⟨"1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LB_1LC---", "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99 ]⟩,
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
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G105_1_0

def group105 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---", "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LB_1LC---"]
    ["1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---"]
    [⟨G105_1_0.cert.first, G105_1_0.cert.second, G105_1_0.WeightedTransfer⟩] (by decide)

namespace G107_0_2
def cert : Certificate := ⟨"1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE", "1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_0LF1RA", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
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
end G107_0_2

def group107 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE", "1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_0LF1RA"]
    ["1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_0LF1RA"]
    [⟨G107_0_2.cert.first, G107_0_2.cert.second, G107_0_2.WeightedTransfer⟩] (by decide)

namespace G109_0_1
def cert : Certificate := ⟨"1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA", "1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33 ]⟩,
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
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G109_0_1

def group109 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA", "1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA"]
    ["1RB1LF_1LC1RB_0LE1LD_1LB0RD_1RF---_1LA0LA"]
    [⟨G109_0_1.cert.first, G109_0_1.cert.second, G109_0_1.WeightedTransfer⟩] (by decide)

namespace G112_0_3
def cert : Certificate := ⟨"1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_1LA1LC_1RA1LE_1RF0LD_---0RE", false, false, 0, 0, 2, 16, [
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
end G112_0_3

namespace G112_4_2
def cert : Certificate := ⟨"1RB1LE_1RC1RA_0LD1RB_1LB1LD_1RF0LA_---0RE", "1RB1LE_1RC1RA_0LD0LB_1LB1LD_1RF0LA_---0RE", false, false, 0, 0, 2, 16, [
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
end G112_4_2

namespace G112_1_5
def cert : Certificate := ⟨"1RB1RA_1LC1LD_0RA1LB_1LB1RE_1LF0RD_---0LE", "1RB1RA_1LC1LD_0RA0RB_1LB1RE_1LF0RD_---0LE", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G112_1_5

def group112 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RA_1LC1LD_0RA1LB_1LB1RE_1LF0RD_---0LE", "1RB1LE_1RC1RA_0LD0LB_1LB1LD_1RF0LA_---0RE", "1RB1RD_0LC0LA_1LA1LC_1RA1LE_1RF0LD_---0RE", "1RB1LE_1RC1RA_0LD1RB_1LB1LD_1RF0LA_---0RE", "1RB1RA_1LC1LD_0RA0RB_1LB1RE_1LF0RD_---0LE"]
    ["1RB1LE_1RC1RA_0LD0LB_1LB1LD_1RF0LA_---0RE", "1RB1RD_0LC0LA_1LA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RA_1LC1LD_0RA0RB_1LB1RE_1LF0RD_---0LE"]
    [⟨G112_0_3.cert.first, G112_0_3.cert.second, G112_0_3.WeightedTransfer⟩,
     ⟨G112_4_2.cert.first, G112_4_2.cert.second, G112_4_2.WeightedTransfer⟩,
     ⟨G112_1_5.cert.first, G112_1_5.cert.second, G112_1_5.WeightedTransfer⟩] (by decide)

namespace G113_0_1
def cert : Certificate := ⟨"1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA", "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA0RE", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68 ]⟩,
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G113_0_1

def group113 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA", "1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA0RE"]
    ["1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA0RE"]
    [⟨G113_0_1.cert.first, G113_0_1.cert.second, G113_0_1.WeightedTransfer⟩] (by decide)

namespace G115_1_0
def cert : Certificate := ⟨"1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0LF1LB", "1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68 ]⟩,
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
end G115_1_0

def group115 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB", "1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0LF1LB"]
    ["1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB"]
    [⟨G115_1_0.cert.first, G115_1_0.cert.second, G115_1_0.WeightedTransfer⟩] (by decide)

namespace G123_1_0
def cert : Certificate := ⟨"1RB0RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LC", "1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99 ]⟩,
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
end G123_1_0

def group123 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE", "1RB0RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LC"]
    ["1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE"]
    [⟨G123_1_0.cert.first, G123_1_0.cert.second, G123_1_0.WeightedTransfer⟩] (by decide)

namespace G125_2_4
def cert : Certificate := ⟨"1RB1RC_1LA1RE_0RD0LC_1LB0RF_1RC0RE_0RE---", "1RB1RC_1LA1RE_0RD0LC_1LB1RF_1RC0RE_1LE---", false, false, 0, 0, 2, 16, [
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
end G125_2_4

def group125 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RC_1LA1RE_0RD0LC_1LB0RF_1RC0RE_0RE---", "1RB1RC_1LA1RE_0RD0LC_1LB1RF_1RC0RE_1LE---"]
    ["1RB1RC_1LA1RE_0RD0LC_1LB1RF_1RC0RE_1LE---"]
    [⟨G125_2_4.cert.first, G125_2_4.cert.second, G125_2_4.WeightedTransfer⟩] (by decide)

namespace G129_1_0
def cert : Certificate := ⟨"1RB1RF_1LC0LB_1RE0LD_1LB0RC_0RA0RC_1RE---", "1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G129_1_0

def group129 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---", "1RB1RF_1LC0LB_1RE0LD_1LB0RC_0RA0RC_1RE---"]
    ["1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---"]
    [⟨G129_1_0.cert.first, G129_1_0.cert.second, G129_1_0.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
