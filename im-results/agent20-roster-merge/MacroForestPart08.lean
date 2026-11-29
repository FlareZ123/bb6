import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G265_1_0
def cert : Certificate := ⟨"1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---", "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [70,70,68,68,33,33,33,33,70,70,68,68,33,33,33,33,70,70,68,68,33,33,33,33,70,70,68,68,33,33,33,33 ]⟩,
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
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G265_1_0

namespace G265_2_0
def cert : Certificate := ⟨"1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---", "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [70,70,132,132,33,33,33,33,70,70,132,132,33,33,33,33,70,70,132,132,33,33,33,33,70,70,132,132,33,33,33,33 ]⟩,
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
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G265_2_0

def group265 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---", "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---", "1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC", "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---", "1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC"]
    ["1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", "1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC", "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---"]
    [⟨G265_1_0.cert.first, G265_1_0.cert.second, G265_1_0.WeightedTransfer⟩,
     ⟨G265_2_0.cert.first, G265_2_0.cert.second, G265_2_0.WeightedTransfer⟩,
     ⟨G265_8_0.cert.first, G265_8_0.cert.second, G265_8_0.WeightedTransfer⟩] (by decide)

namespace G291_0_1
def cert : Certificate := ⟨"1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA", "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA1LF", false, false, 0, 0, 2, 16, [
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
end G291_0_1

def group291 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA", "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA1LF"]
    ["1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA1LF"]
    [⟨G291_0_1.cert.first, G291_0_1.cert.second, G291_0_1.WeightedTransfer⟩] (by decide)

namespace G295_1_0
def cert : Certificate := ⟨"1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA---", "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---", false, false, 33, 35, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 0 root (by decide) (by decide) h
end G295_1_0

def group295 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---", "1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA---"]
    ["1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---"]
    [⟨G295_1_0.cert.first, G295_1_0.cert.second, G295_1_0.WeightedTransfer⟩] (by decide)

namespace G297_0_1
def cert : Certificate := ⟨"1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---0LB", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G297_0_1

namespace G297_5_0
def cert : Certificate := ⟨"1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---1LD", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD", false, false, 0, 0, 2, 16, [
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
end G297_5_0

def group297 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---0LB", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---0LB", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---1LD", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---"]
    ["1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---0LB", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---0LB", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---"]
    [⟨G297_0_1.cert.first, G297_0_1.cert.second, G297_0_1.WeightedTransfer⟩,
     ⟨G297_5_0.cert.first, G297_5_0.cert.second, G297_5_0.WeightedTransfer⟩,
     ⟨G297_6_0.cert.first, G297_6_0.cert.second, G297_6_0.WeightedTransfer⟩] (by decide)

namespace G298_0_1
def cert : Certificate := ⟨"1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LA---", false, false, 0, 0, 2, 16, [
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
end G298_0_1

def group298 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LA---"]
    ["1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LA---"]
    [⟨G298_0_1.cert.first, G298_0_1.cert.second, G298_0_1.WeightedTransfer⟩] (by decide)

namespace G302_0_1
def cert : Certificate := ⟨"1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE", "1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G302_0_1

def group302 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE", "1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC", "1RB0LC_1RC---_0RD1RD_1LE0RE_0LA0LF_1RC1LA", "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC", "1RB1LE_1RC---_0RD1RD_1LE0RE_0LA0LF_1RC1LA", "1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"]
    ["1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC", "1RB0LC_1RC---_0RD1RD_1LE0RE_0LA0LF_1RC1LA", "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC", "1RB1LE_1RC---_0RD1RD_1LE0RE_0LA0LF_1RC1LA", "1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"]
    [⟨G302_0_1.cert.first, G302_0_1.cert.second, G302_0_1.WeightedTransfer⟩] (by decide)

namespace G310_1_0
def cert : Certificate := ⟨"1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RB1LD_1RC---", "1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---", false, false, 0, 0, 2, 16, [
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
end G310_1_0

namespace G310_3_0
def cert : Certificate := ⟨"1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RF1LD_1RC---", "1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---", false, false, 0, 0, 2, 16, [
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G310_3_0

def group310 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---", "1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RB1LD_1RC---", "1RB0LD_0LB1RC_1RD---_1LA0LE_0LF0RA_0RC1LE", "1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RF1LD_1RC---"]
    ["1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---", "1RB0LD_0LB1RC_1RD---_1LA0LE_0LF0RA_0RC1LE"]
    [⟨G310_1_0.cert.first, G310_1_0.cert.second, G310_1_0.WeightedTransfer⟩,
     ⟨G310_3_0.cert.first, G310_3_0.cert.second, G310_3_0.WeightedTransfer⟩] (by decide)

namespace G313_2_0
def cert : Certificate := ⟨"1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---", "1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---", false, false, 0, 0, 2, 16, [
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
end G313_2_0

def group313 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---", "1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---"]
    ["1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---"]
    [⟨G313_2_0.cert.first, G313_2_0.cert.second, G313_2_0.WeightedTransfer⟩] (by decide)

namespace G315_1_0
def cert : Certificate := ⟨"1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---", "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---", false, false, 0, 0, 2, 16, [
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
end G315_1_0

def group315 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---", "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---"]
    ["1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---"]
    [⟨G315_1_0.cert.first, G315_1_0.cert.second, G315_1_0.WeightedTransfer⟩] (by decide)

namespace G322_0_4
def cert : Certificate := ⟨"1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE", "1RB---_1LC0LE_1RD0LB_0LD1RA_0LF0RC_0RA1LE", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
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
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G322_0_4

namespace G322_3_0
def cert : Certificate := ⟨"1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE", "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G322_3_0

def group322 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE", "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE", "1RB---_1LC0LE_1RD0LB_0LD1RA_0LF0RC_0RA1LE", "1RB0RD_1LC0LE_1RA0LB_0LC---_0LF0RC_0RA1LE"]
    ["1RB---_1LC0LE_1RD0LB_0LD1RA_0LF0RC_0RA1LE", "1RB0RD_1LC0LE_1RA0LB_0LC---_0LF0RC_0RA1LE"]
    [⟨G322_0_4.cert.first, G322_0_4.cert.second, G322_0_4.WeightedTransfer⟩,
     ⟨G322_3_0.cert.first, G322_3_0.cert.second, G322_3_0.WeightedTransfer⟩] (by decide)

namespace G328_0_2
def cert : Certificate := ⟨"1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA", "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G328_0_2

def group328 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA", "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA"]
    ["1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA"]
    [⟨G328_0_2.cert.first, G328_0_2.cert.second, G328_0_2.WeightedTransfer⟩] (by decide)

namespace G333_0_1
def cert : Certificate := ⟨"1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF", "1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,66,66,66,66,99,99,134,134,134,134,66,66,99,99,66,66,66,66,66,66,99,99,99,99,99,99,66,66,99,99 ]⟩,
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G333_0_1

namespace G333_2_0
def cert : Certificate := ⟨"1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF", "1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [33,33,33,33,70,70,70,70,33,33,33,33,66,66,66,66,33,33,33,33,70,70,70,70,33,33,33,33,66,66,66,66 ]⟩,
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
end G333_2_0

def group333 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF", "1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF", "1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF"]
    ["1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF"]
    [⟨G333_0_1.cert.first, G333_0_1.cert.second, G333_0_1.WeightedTransfer⟩,
     ⟨G333_2_0.cert.first, G333_2_0.cert.second, G333_2_0.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
