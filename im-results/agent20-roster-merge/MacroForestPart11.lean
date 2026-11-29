import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G469_3_0
def cert : Certificate := ⟨"1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0LC---", "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", false, false, 0, 0, 2, 16, [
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
end G469_3_0

def group469 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", "1RB1RE_0LC0RE_1LD1LB_1RE0LF_1RC0RA_1LC---", "1RB1RB_0LC0RE_1LD1LB_1RE1LF_1RC0RA_1LC---", "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0LC---"]
    ["1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", "1RB1RE_0LC0RE_1LD1LB_1RE0LF_1RC0RA_1LC---", "1RB1RB_0LC0RE_1LD1LB_1RE1LF_1RC0RA_1LC---"]
    [⟨G469_3_0.cert.first, G469_3_0.cert.second, G469_3_0.WeightedTransfer⟩] (by decide)

namespace G477_2_1
def cert : Certificate := ⟨"1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0RB_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LB_1RA---", false, false, 0, 0, 2, 16, [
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
end G477_2_1

def group477 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LB_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0RB_1RA---"]
    ["1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LB_1RA---"]
    [⟨G477_2_1.cert.first, G477_2_1.cert.second, G477_2_1.WeightedTransfer⟩] (by decide)

namespace G478_3_4
def cert : Certificate := ⟨"1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LA_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LD_1RA---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G478_3_4

def group478 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---", "1RB1LD_1RC0RB_1LA1RC_1LE0LA_0LF1LC_1RD---", "1RB1LD_1RC0RB_1LA1RC_1RE0LA_1LF1LE_1LC---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LA_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LD_1RA---"]
    ["1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---", "1RB1LD_1RC0RB_1LA1RC_1LE0LA_0LF1LC_1RD---", "1RB1LD_1RC0RB_1LA1RC_1RE0LA_1LF1LE_1LC---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LD_1RA---"]
    [⟨G478_3_4.cert.first, G478_3_4.cert.second, G478_3_4.WeightedTransfer⟩] (by decide)

namespace G482_1_0
def cert : Certificate := ⟨"1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LE---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---", false, false, 0, 0, 2, 16, [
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
  none,
  none,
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
end G482_1_0

namespace G482_3_0
def cert : Certificate := ⟨"1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LC---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G482_3_0

def group482 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LE---", "1RB0LC_0RC1RE_1RD0RF_0LB0RA_1LF---_0LA0LF", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LC---"]
    ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---", "1RB0LC_0RC1RE_1RD0RF_0LB0RA_1LF---_0LA0LF"]
    [⟨G482_1_0.cert.first, G482_1_0.cert.second, G482_1_0.WeightedTransfer⟩,
     ⟨G482_3_0.cert.first, G482_3_0.cert.second, G482_3_0.WeightedTransfer⟩] (by decide)

namespace G483_1_0
def cert : Certificate := ⟨"1RB0LA_1RC---_0LD1RD_0RB0RE_0RF1RC_1LF0LA", "1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA", false, false, 0, 0, 2, 16, [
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
end G483_1_0

def group483 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA", "1RB0LA_1RC---_0LD1RD_0RB0RE_0RF1RC_1LF0LA"]
    ["1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA"]
    [⟨G483_1_0.cert.first, G483_1_0.cert.second, G483_1_0.WeightedTransfer⟩] (by decide)

namespace G491_2_0
def cert : Certificate := ⟨"1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---", false, false, 0, 0, 2, 16, [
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G491_2_0

def group491 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LE---"]
    ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LE---"]
    [⟨G491_2_0.cert.first, G491_2_0.cert.second, G491_2_0.WeightedTransfer⟩] (by decide)

namespace G493_1_0
def cert : Certificate := ⟨"1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB", "1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G493_1_0

def group493 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB", "1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB"]
    ["1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB"]
    [⟨G493_1_0.cert.first, G493_1_0.cert.second, G493_1_0.WeightedTransfer⟩] (by decide)

namespace G497_0_4
def cert : Certificate := ⟨"1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC", "1RB1RD_1LC0LC_0RD0LB_1RF1LE_0RB---_0RA1RC", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [39,39,39,39,33,33,33,33,99,99,99,99,33,33,33,33,39,39,39,39,33,33,33,33,99,99,99,99,33,33,33,33 ]⟩,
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
end G497_0_4

namespace G497_5_0
def cert : Certificate := ⟨"1RB1RF_1LC0LC_0RD0LB_1RE0LC_0RA1RC_1RE---", "1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,67,67,67,67,33,33,33,33,66,66,66,66,33,33,33,33,67,67,67,67 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [66,66,66,66,33,33,33,33,132,132,132,132,33,33,33,33,66,66,66,66,33,33,33,33,132,132,132,132,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G497_5_0

namespace G497_3_0
def cert : Certificate := ⟨"1RB1RF_1LC0LC_0RD0LB_1RE1RE_0RA1RC_1RE---", "1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,67,67,67,67,33,33,33,33,66,66,66,66,33,33,33,33,67,67,67,67 ]⟩,
  none,
  none,
  none,
  none,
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
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G497_3_0

def group497 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC", "1RB1RE_1LC0LD_0RB0LB_0RE0LB_1RF---_0RA1RC", "1RB1RF_1LC0LC_0RD0LB_1LC1RE_0RA1RC_1RE---", "1RB1RF_1LC0LC_0RD0LB_1RE1RE_0RA1RC_1RE---", "1RB1RD_1LC0LC_0RD0LB_1RF1LE_0RB---_0RA1RC", "1RB1RF_1LC0LC_0RD0LB_1RE0LC_0RA1RC_1RE---"]
    ["1RB1RE_1LC0LD_0RB0LB_0RE0LB_1RF---_0RA1RC", "1RB1RF_1LC0LC_0RD0LB_1LC1RE_0RA1RC_1RE---", "1RB1RD_1LC0LC_0RD0LB_1RF1LE_0RB---_0RA1RC"]
    [⟨G497_0_4.cert.first, G497_0_4.cert.second, G497_0_4.WeightedTransfer⟩,
     ⟨G497_5_0.cert.first, G497_5_0.cert.second, G497_5_0.WeightedTransfer⟩,
     ⟨G497_3_0.cert.first, G497_3_0.cert.second, G497_3_0.WeightedTransfer⟩] (by decide)

namespace G506_2_1
def cert : Certificate := ⟨"1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0RA---", "1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0LA---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G506_2_1

def group506 : GroupReduction weightedP :=
  byEdges weightedP ["1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---", "1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0LA---", "1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0RA---"]
    ["1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---", "1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0LA---"]
    [⟨G506_2_1.cert.first, G506_2_1.cert.second, G506_2_1.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
