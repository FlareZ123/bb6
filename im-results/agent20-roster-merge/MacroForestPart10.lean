import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G387_1_0
def cert : Certificate := ⟨"1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_1LE0LA", "1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE", false, false, 0, 0, 2, 16, [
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
end G387_1_0

def group387 : GroupReduction weightedP :=
  byEdges weightedP ["1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE", "1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_1LE0LA"]
    ["1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE"]
    [⟨G387_1_0.cert.first, G387_1_0.cert.second, G387_1_0.WeightedTransfer⟩] (by decide)

namespace G392_1_0
def cert : Certificate := ⟨"1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---", "1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G392_1_0

def group392 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---", "1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---"]
    ["1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---"]
    [⟨G392_1_0.cert.first, G392_1_0.cert.second, G392_1_0.WeightedTransfer⟩] (by decide)

namespace G395_2_0
def cert : Certificate := ⟨"1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---", "1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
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
end G395_2_0

def group395 : GroupReduction weightedP :=
  byEdges weightedP ["1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LE---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---"]
    ["1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LE---"]
    [⟨G395_2_0.cert.first, G395_2_0.cert.second, G395_2_0.WeightedTransfer⟩] (by decide)

namespace G396_1_0
def cert : Certificate := ⟨"1RB1RE_1LC0RA_1RA0LD_1LC0LE_0LF0RA_---1RC", "1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC", false, false, 0, 0, 2, 16, [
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
end G396_1_0

def group396 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC", "1RB1RE_1LC0RA_1RA0LD_1LC0LE_0LF0RA_---1RC"]
    ["1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC"]
    [⟨G396_1_0.cert.first, G396_1_0.cert.second, G396_1_0.WeightedTransfer⟩] (by decide)

namespace G399_0_1
def cert : Certificate := ⟨"1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA", "1RB0LE_0RC1RC_0RD1LA_1LD0LA_0LF1LC_---1RD", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33 ]⟩,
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
end G399_0_1

def group399 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA", "1RB0LE_0RC1RC_0RD1LA_1LD0LA_0LF1LC_---1RD", "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC"]
    ["1RB0LE_0RC1RC_0RD1LA_1LD0LA_0LF1LC_---1RD", "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC"]
    [⟨G399_0_1.cert.first, G399_0_1.cert.second, G399_0_1.WeightedTransfer⟩] (by decide)

namespace G409_1_0
def cert : Certificate := ⟨"1RB0LD_0RC1LF_1LD1RC_1LE0RF_---1LA_1LF0LA", "1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA", false, false, 2, 2, 2, 16, [
  none,
  none,
  none,
  none,
  none,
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
  some ⟨0, [66,66,136,99,33,33,33,33,66,66,136,99,33,33,33,33,66,66,136,99,33,33,33,33,66,66,136,99,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G409_1_0

def group409 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA", "1RB0LD_0RC1LF_1LD1RC_1LE0RF_---1LA_1LF0LA"]
    ["1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA"]
    [⟨G409_1_0.cert.first, G409_1_0.cert.second, G409_1_0.WeightedTransfer⟩] (by decide)

namespace G410_0_1
def cert : Certificate := ⟨"1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE", "1RB1LE_1RC1RA_0LD0LB_1LE1LD_1RF0LA_---0RE", false, false, 0, 0, 2, 16, [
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
end G410_0_1

def group410 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE", "1RB1LE_1RC1RA_0LD0LB_1LE1LD_1RF0LA_---0RE"]
    ["1RB1LE_1RC1RA_0LD0LB_1LE1LD_1RF0LA_---0RE"]
    [⟨G410_0_1.cert.first, G410_0_1.cert.second, G410_0_1.WeightedTransfer⟩] (by decide)

namespace G411_0_1
def cert : Certificate := ⟨"1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB", "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1RF1LB", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33 ]⟩,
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
end G411_0_1

def group411 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB", "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1RF1LB"]
    ["1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1RF1LB"]
    [⟨G411_0_1.cert.first, G411_0_1.cert.second, G411_0_1.WeightedTransfer⟩] (by decide)

namespace G414_0_1
def cert : Certificate := ⟨"1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF", "1RB1RC_1LA---_0RE1LD_1RF0LC_1RA1RF_1RE0LF", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G414_0_1

def group414 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF", "1RB1RC_1LA---_0RE1LD_1RF0LC_1RA1RF_1RE0LF"]
    ["1RB1RC_1LA---_0RE1LD_1RF0LC_1RA1RF_1RE0LF"]
    [⟨G414_0_1.cert.first, G414_0_1.cert.second, G414_0_1.WeightedTransfer⟩] (by decide)

namespace G418_1_0
def cert : Certificate := ⟨"1RB1LA_1LC0RF_---0LD_1RE0LE_1LA0LB_1RA1RF", "1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,134,99,33,33,33,33,66,66,134,99,33,33,33,33,66,66,134,99,33,33,33,33,66,66,134,99,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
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
end G418_1_0

def group418 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB", "1RB1LA_1LC0RF_---0LD_1RE0LE_1LA0LB_1RA1RF"]
    ["1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB"]
    [⟨G418_1_0.cert.first, G418_1_0.cert.second, G418_1_0.WeightedTransfer⟩] (by decide)

namespace G421_1_3
def cert : Certificate := ⟨"1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF", "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G421_1_3

def group421 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF", "1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF", "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---", "1RB0LE_0RC1RB_1LC1RD_0RF0LA_0RD1LE_1LA---"]
    ["1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF", "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---", "1RB0LE_0RC1RB_1LC1RD_0RF0LA_0RD1LE_1LA---"]
    [⟨G421_1_3.cert.first, G421_1_3.cert.second, G421_1_3.WeightedTransfer⟩] (by decide)

namespace G428_0_1
def cert : Certificate := ⟨"1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA", "1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA0RF", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [66,66,101,101,33,33,33,33,66,66,101,101,33,33,33,33,66,66,101,101,33,33,33,33,66,66,101,101,33,33,33,33 ]⟩,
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
end G428_0_1

def group428 : GroupReduction weightedP :=
  byEdges weightedP ["1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA", "1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA0RF"]
    ["1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA0RF"]
    [⟨G428_0_1.cert.first, G428_0_1.cert.second, G428_0_1.WeightedTransfer⟩] (by decide)

namespace G429_3_0
def cert : Certificate := ⟨"1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G429_3_0

def group429 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LD---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RA---"]
    ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LD---"]
    [⟨G429_3_0.cert.first, G429_3_0.cert.second, G429_3_0.WeightedTransfer⟩] (by decide)

namespace G437_1_3
def cert : Certificate := ⟨"1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB", "1RB1RA_1RC1LB_1LD0RA_0RA0LE_---0LF_0RC0LB", false, false, 0, 0, 2, 16, [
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
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,132,132,66,66,33,33,33,33,132,132,66,66,33,33,33,33,132,132,66,66,33,33,33,33,132,132,66,66 ]⟩,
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
end G437_1_3

namespace G437_2_1
def cert : Certificate := ⟨"1RB1RA_1RC1LB_1LD0RA_1RA0LE_---0LF_0RD0LB", "1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB", false, false, 0, 0, 2, 16, [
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
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,101,101,66,66,33,33,33,33,101,101,66,66,33,33,33,33,101,101,66,66,33,33,33,33,101,101,66,66 ]⟩,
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
end G437_2_1

def group437 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB", "1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB", "1RB1RA_1RC1LB_1LD0RA_1RA0LE_---0LF_0RD0LB", "1RB1RA_1RC1LB_1LD0RA_0RA0LE_---0LF_0RC0LB"]
    ["1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB", "1RB1RA_1RC1LB_1LD0RA_0RA0LE_---0LF_0RC0LB"]
    [⟨G437_1_3.cert.first, G437_1_3.cert.second, G437_1_3.WeightedTransfer⟩,
     ⟨G437_2_1.cert.first, G437_2_1.cert.second, G437_2_1.WeightedTransfer⟩] (by decide)

namespace G447_0_1
def cert : Certificate := ⟨"1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE", "1RB1RE_0LC0RE_1RD1LC_---1LA_1RA0LF_0RC1LE", false, false, 0, 0, 2, 16, [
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
end G447_0_1

def group447 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE", "1RB1RE_0LC0RE_1RD1LC_---1LA_1RA0LF_0RC1LE"]
    ["1RB1RE_0LC0RE_1RD1LC_---1LA_1RA0LF_0RC1LE"]
    [⟨G447_0_1.cert.first, G447_0_1.cert.second, G447_0_1.WeightedTransfer⟩] (by decide)

namespace G450_1_5
def cert : Certificate := ⟨"1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_1LD---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,132,132,132,132,33,33,33,33,66,66,66,66,33,33,33,33,132,132,132,132,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,70,70,70,70,33,33,33,33,66,66,66,66,33,33,33,33,70,70,70,70 ]⟩,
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G450_1_5

namespace G450_2_1
def cert : Certificate := ⟨"1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LD---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,132,132,132,132,33,33,33,33,66,66,66,66,33,33,33,33,132,132,132,132,33,33,33,33,66,66,66,66 ]⟩,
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
end G450_2_1

namespace G450_3_1
def cert : Certificate := ⟨"1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---", false, false, 0, 0, 2, 16, [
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
end G450_3_1

def group450 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LD---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_0RB---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_1LD---"]
    ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_0RB---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_1LD---"]
    [⟨G450_1_5.cert.first, G450_1_5.cert.second, G450_1_5.WeightedTransfer⟩,
     ⟨G450_2_1.cert.first, G450_2_1.cert.second, G450_2_1.WeightedTransfer⟩,
     ⟨G450_3_1.cert.first, G450_3_1.cert.second, G450_3_1.WeightedTransfer⟩] (by decide)

namespace G462_1_0
def cert : Certificate := ⟨"1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC", "1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G462_1_0

def group462 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC", "1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC"]
    ["1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC"]
    [⟨G462_1_0.cert.first, G462_1_0.cert.second, G462_1_0.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
