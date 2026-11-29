import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G337_6_0
def cert : Certificate := ⟨"1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_0LA0RB", "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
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
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G337_6_0

namespace G337_1_8
def cert : Certificate := ⟨"1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LE---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 2 3 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 3 root (by decide) (by decide) h
end G337_1_8

namespace G337_4_1
def cert : Certificate := ⟨"1RB0LB_0RC0LF_1LD1RE_0LA---_0RF0RD_0LA0RB", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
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
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G337_4_1

namespace G337_5_1
def cert : Certificate := ⟨"1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LD_0RD1RB", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---", false, false, 2, 2, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G337_5_1

namespace G337_7_1
def cert : Certificate := ⟨"1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RC---", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G337_7_1

def group337 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---", "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LA---", "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF1RB_0LA0RB", "1RB0LB_0RC0LF_1LD1RE_0LA---_0RF0RD_0LA0RB", "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LD_0RD1RB", "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_0LA0RB", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RC---", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LE---"]
    ["1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LE---"]
    [⟨G337_6_0.cert.first, G337_6_0.cert.second, G337_6_0.WeightedTransfer⟩,
     ⟨G337_1_8.cert.first, G337_1_8.cert.second, G337_1_8.WeightedTransfer⟩,
     ⟨G337_2_0.cert.first, G337_2_0.cert.second, G337_2_0.WeightedTransfer⟩,
     ⟨G337_3_0.cert.first, G337_3_0.cert.second, G337_3_0.WeightedTransfer⟩,
     ⟨G337_4_1.cert.first, G337_4_1.cert.second, G337_4_1.WeightedTransfer⟩,
     ⟨G337_5_1.cert.first, G337_5_1.cert.second, G337_5_1.WeightedTransfer⟩,
     ⟨G337_7_1.cert.first, G337_7_1.cert.second, G337_7_1.WeightedTransfer⟩] (by decide)

namespace G341_0_1
def cert : Certificate := ⟨"1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_0RA1LC_1RA1LE_1RF0LD_---0RE", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G341_0_1

def group341 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_0RA1LC_1RA1LE_1RF0LD_---0RE"]
    ["1RB1RD_0LC0LA_0RA1LC_1RA1LE_1RF0LD_---0RE"]
    [⟨G341_0_1.cert.first, G341_0_1.cert.second, G341_0_1.WeightedTransfer⟩] (by decide)

namespace G345_1_0
def cert : Certificate := ⟨"1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RD---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [66,66,66,66,33,33,33,33,105,105,105,105,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33 ]⟩,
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G345_1_0

namespace G345_2_0
def cert : Certificate := ⟨"1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LB---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [66,66,66,66,33,33,33,33,136,136,136,136,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33 ]⟩,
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G345_2_0

def group345 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RD---", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LB---"]
    ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---"]
    [⟨G345_1_0.cert.first, G345_1_0.cert.second, G345_1_0.WeightedTransfer⟩,
     ⟨G345_2_0.cert.first, G345_2_0.cert.second, G345_2_0.WeightedTransfer⟩] (by decide)

def group354 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0LA1RD_1RD1LC_1RE0RF_1RB---_1LB1RF", "1RB1LA_0RC1LD_1LA0RE_1LF0LA_1LD1RE_1LB---", "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF", "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF", "1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF", "1RB1LA_0RC1LE_1LC0RD_1LE1RD_1LF0LA_1LB---", "1RB1LA_0RC1LE_0LC0RD_1LE1RD_1LF0LA_1LB---"]
    ["1RB0LC_0LA1RD_1RD1LC_1RE0RF_1RB---_1LB1RF", "1RB1LA_0RC1LD_1LA0RE_1LF0LA_1LD1RE_1LB---", "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF", "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF", "1RB1LA_0RC1LE_1LC0RD_1LE1RD_1LF0LA_1LB---", "1RB1LA_0RC1LE_0LC0RD_1LE1RD_1LF0LA_1LB---"]
    [⟨G354_5_3.cert.first, G354_5_3.cert.second, G354_5_3.WeightedTransfer⟩] (by decide)

namespace G368_1_0
def cert : Certificate := ⟨"1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB", "1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE", false, true, 20, 20, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G368_1_0

def group368 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE", "1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB"]
    ["1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE"]
    [⟨G368_1_0.cert.first, G368_1_0.cert.second, G368_1_0.WeightedTransfer⟩] (by decide)

namespace G369_2_0
def cert : Certificate := ⟨"1RB0RC_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RA---", "1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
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
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G369_2_0

namespace G369_5_1
def cert : Certificate := ⟨"1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RA1LC_1LD---", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G369_5_1

namespace G369_6_3
def cert : Certificate := ⟨"1RB---_1RC0RD_1LD1RF_0LF0LE_1LD0LE_0RB0RA", "1RB---_1RC0RE_1LD1RF_1LE0LD_0LF0LD_0RB0RA", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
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
end G369_6_3

def group369 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---", "1RB0RC_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RA---", "1RB---_1RC0RE_1LD1RF_1LE0LD_0LF0LD_0RB0RA", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RA1LC_1LD---", "1RB---_1RC0RD_1LD1RF_0LF0LE_1LD0LE_0RB0RA", "1RB1LD_1RC0RB_0RD0RB_0LE0LF_1LA0LC_1LE---"]
    ["1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---", "1RB---_1RC0RE_1LD1RF_1LE0LD_0LF0LD_0RB0RA", "1RB1LD_1RC0RB_0RD0RB_0LE0LF_1LA0LC_1LE---"]
    [⟨G369_2_0.cert.first, G369_2_0.cert.second, G369_2_0.WeightedTransfer⟩,
     ⟨G369_5_1.cert.first, G369_5_1.cert.second, G369_5_1.WeightedTransfer⟩,
     ⟨G369_6_3.cert.first, G369_6_3.cert.second, G369_6_3.WeightedTransfer⟩] (by decide)

namespace G377_0_2
def cert : Certificate := ⟨"1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE", "1RB0RE_1LC0RA_1LA0LD_0RB---_0RF0LB_0LC1RE", false, false, 0, 0, 2, 16, [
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G377_0_2

namespace G377_1_0
def cert : Certificate := ⟨"1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LC1RE", "1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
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
end G377_1_0

def group377 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE", "1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LC1RE", "1RB0RE_1LC0RA_1LA0LD_0RB---_0RF0LB_0LC1RE", "1RB0RE_1LC0RA_0RC1LD_1LA---_0RF0LB_0LD1RE"]
    ["1RB0RE_1LC0RA_1LA0LD_0RB---_0RF0LB_0LC1RE", "1RB0RE_1LC0RA_0RC1LD_1LA---_0RF0LB_0LD1RE"]
    [⟨G377_0_2.cert.first, G377_0_2.cert.second, G377_0_2.WeightedTransfer⟩,
     ⟨G377_1_0.cert.first, G377_1_0.cert.second, G377_1_0.WeightedTransfer⟩] (by decide)

namespace G381_0_3
def cert : Certificate := ⟨"1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA", "1RB0RF_1LC1LE_1RA1LD_0RB---_0LB0RA_1RE1LF", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G381_0_3

def group381 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA", "1RB0RE_1LC1LF_1RA1LD_1LB---_1RF1RF_0LB0RA", "1RB0RE_1LC1LF_1RA0LD_1LB---_1RF1RA_0LB0RA", "1RB0RF_1LC1LE_1RA1LD_0RB---_0LB0RA_1RE1LF"]
    ["1RB0RE_1LC1LF_1RA1LD_1LB---_1RF1RF_0LB0RA", "1RB0RE_1LC1LF_1RA0LD_1LB---_1RF1RA_0LB0RA", "1RB0RF_1LC1LE_1RA1LD_0RB---_0LB0RA_1RE1LF"]
    [⟨G381_0_3.cert.first, G381_0_3.cert.second, G381_0_3.WeightedTransfer⟩] (by decide)

namespace G383_1_0
def cert : Certificate := ⟨"1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0LC_---0RA", "1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G383_1_0

def group383 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA", "1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0LC_---0RA", "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1RD0LC_---0RA"]
    ["1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA", "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1RD0LC_---0RA"]
    [⟨G383_1_0.cert.first, G383_1_0.cert.second, G383_1_0.WeightedTransfer⟩] (by decide)

namespace G386_1_0
def cert : Certificate := ⟨"1RB1RF_1RC---_1RD0RD_1LE1RC_1RA1LE_1RE0LF", "1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF", false, true, 2, 3, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G386_1_0

def group386 : GroupReduction weightedP :=
  byEdges weightedP ["1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF", "1RB1RF_1RC---_1RD0RD_1LE1RC_1RA1LE_1RE0LF"]
    ["1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF"]
    [⟨G386_1_0.cert.first, G386_1_0.cert.second, G386_1_0.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
