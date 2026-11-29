import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G7_7_2
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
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
end G7_7_2

namespace G7_3_8
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LD---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99 ]⟩,
  none,
  none,
  none,
  none,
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
end G7_3_8

namespace G7_11_2
def cert : Certificate := ⟨"1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99 ]⟩,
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
end G7_11_2

namespace G7_1_14
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LA---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,134,134,134,134,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99 ]⟩,
  none,
  none,
  none,
  none,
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
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G7_1_14

namespace G7_0_17
def cert : Certificate := ⟨"1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB", "1RB0LD_0RC---_1LD0RF_0LE0RD_0RA1LF_0LA1LB", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68,33,33,33,33,66,66,68,68 ]⟩,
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
end G7_0_17

namespace G7_12_19
def cert : Certificate := ⟨"1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LC---", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99 ]⟩,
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
end G7_12_19

namespace G7_5_1
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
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
end G7_5_1

namespace G7_15_12
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LD---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LE---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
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
end G7_15_12

def group7 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LB---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LA---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LE---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LE---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LA---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LD---", "1RB0LD_0RC---_1LD0RF_0LE0RD_0RA1LF_0LA1LB", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LC---"]
    ["1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0LA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LA---", "1RB0LD_0RC---_1LD0RF_0LE0RD_0RA1LF_0LA1LB", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LC---"]
    [⟨G7_7_2.cert.first, G7_7_2.cert.second, G7_7_2.WeightedTransfer⟩,
     ⟨G7_3_8.cert.first, G7_3_8.cert.second, G7_3_8.WeightedTransfer⟩,
     ⟨G7_11_2.cert.first, G7_11_2.cert.second, G7_11_2.WeightedTransfer⟩,
     ⟨G7_1_14.cert.first, G7_1_14.cert.second, G7_1_14.WeightedTransfer⟩,
     ⟨G7_0_17.cert.first, G7_0_17.cert.second, G7_0_17.WeightedTransfer⟩,
     ⟨G7_12_19.cert.first, G7_12_19.cert.second, G7_12_19.WeightedTransfer⟩,
     ⟨G7_5_1.cert.first, G7_5_1.cert.second, G7_5_1.WeightedTransfer⟩,
     ⟨G7_15_12.cert.first, G7_15_12.cert.second, G7_15_12.WeightedTransfer⟩] (by decide)

namespace G31_1_7
def cert : Certificate := ⟨"1RB0LB_0LC0RE_0RE0LD_1LA1LB_1RF---_1LC0RB", "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---", true, false, 19, 20, 2, 16, [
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
  some ⟨0, [33,33,33,33,134,134,134,134,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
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
end G31_1_7

namespace G31_4_8
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", false, false, 0, 0, 2, 16, [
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
end G31_4_8

namespace G31_5_15
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RD_0RA---", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,67,67,67,67,33,33,33,33,66,66,66,66,33,33,33,33,67,67,67,67 ]⟩,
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
end G31_5_15

def group31 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LB_0LC0RE_0RE0LD_1LA1LB_1RF---_1LC0RB", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RB---", "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_1LA---", "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---", "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RE---", "1RB1RD_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---", "1RB---_1LC0RF_0RA0LD_1LE1LF_1RF0LF_0LC0RA", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RE---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RD_0RA---", "1RB---_1LC0RF_0RA0LD_1LE1LF_1RB0LF_0LC0RA", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RB---", "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_0RB---"]
    ["1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RB---", "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---", "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RE---", "1RB1RD_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---", "1RB---_1LC0RF_0RA0LD_1LE1LF_1RF0LF_0LC0RA", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RE---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RD_0RA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_0RB---"]
    [⟨G31_1_7.cert.first, G31_1_7.cert.second, G31_1_7.WeightedTransfer⟩,
     ⟨G31_4_8.cert.first, G31_4_8.cert.second, G31_4_8.WeightedTransfer⟩,
     ⟨G31_5_15.cert.first, G31_5_15.cert.second, G31_5_15.WeightedTransfer⟩,
     ⟨G31_6_5.cert.first, G31_6_5.cert.second, G31_6_5.WeightedTransfer⟩,
     ⟨G31_17_5.cert.first, G31_17_5.cert.second, G31_17_5.WeightedTransfer⟩,
     ⟨G31_22_4.cert.first, G31_22_4.cert.second, G31_22_4.WeightedTransfer⟩] (by decide)

namespace G37_1_2
def cert : Certificate := ⟨"1RB0LD_1RC1RE_1LA0RB_0LF1LA_0LC---_0RA0LA", "1RB0LD_1RC1RE_1LA0RB_0LF0RE_0LC---_0RA0LA", false, false, 0, 0, 2, 16, [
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
end G37_1_2

namespace G37_4_1
def cert : Certificate := ⟨"1RB0LD_1RC0RE_1LA0RB_0LF1LA_1RC---_0RA0LA", "1RB0LD_1RC1RE_1LA0RB_0LF1LA_0LC---_0RA0LA", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
end G37_4_1

namespace G37_0_5
def cert : Certificate := ⟨"1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA", "1RB1RF_1LC0RA_1RA0LD_0LE0RF_0RC0LC_0LB---", false, false, 1, 1, 2, 16, [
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
  some ⟨0, [33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66,33,33,33,33,68,68,68,68,33,33,33,33,66,66,66,66 ]⟩,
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
end G37_0_5

def group37 : GroupReduction weightedP :=
  byEdges weightedP ["1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA", "1RB0LD_1RC1RE_1LA0RB_0LF1LA_0LC---_0RA0LA", "1RB0LD_1RC1RE_1LA0RB_0LF0RE_0LC---_0RA0LA", "1RB0LD_1RC0RE_1LA0RB_0LF1LA_1RC---_0RA0LA", "1RB1RF_1LC0RA_1RA0LD_0LE0RF_0RC0LC_0LB---", "1RB1RF_1LC0RA_1RA0LD_0LE1LC_0RC0LC_0LB---"]
    ["1RB0LD_1RC1RE_1LA0RB_0LF0RE_0LC---_0RA0LA", "1RB1RF_1LC0RA_1RA0LD_0LE0RF_0RC0LC_0LB---", "1RB1RF_1LC0RA_1RA0LD_0LE1LC_0RC0LC_0LB---"]
    [⟨G37_1_2.cert.first, G37_1_2.cert.second, G37_1_2.WeightedTransfer⟩,
     ⟨G37_4_1.cert.first, G37_4_1.cert.second, G37_4_1.WeightedTransfer⟩,
     ⟨G37_0_5.cert.first, G37_0_5.cert.second, G37_0_5.WeightedTransfer⟩] (by decide)

namespace G42_0_1
def cert : Certificate := ⟨"1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA", "1RB0LD_0RC0RF_0RD0RA_1LE0RD_1LF---_0LA1LA", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G42_0_1

def group42 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA", "1RB0LD_0RC0RF_0RD0RA_1LE0RD_1LF---_0LA1LA"]
    ["1RB0LD_0RC0RF_0RD0RA_1LE0RD_1LF---_0LA1LA"]
    [⟨G42_0_1.cert.first, G42_0_1.cert.second, G42_0_1.WeightedTransfer⟩] (by decide)

namespace G45_0_2
def cert : Certificate := ⟨"1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA", "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33,35,35,35,35,33,33,33,33 ]⟩,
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G45_0_2

namespace G45_1_0
def cert : Certificate := ⟨"1RB0LC_0RC1RF_1LD1RE_0LA1LA_0RC1RC_---1RA", "1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
end G45_1_0

def group45 : GroupReduction weightedP :=
  byEdges weightedP ["1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA", "1RB0LC_0RC1RF_1LD1RE_0LA1LA_0RC1RC_---1RA", "1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA", "1RB0LD_1LC1RC_---1RA_1LF1RE_0RD1RD_0LA1LA"]
    ["1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA", "1RB0LD_1LC1RC_---1RA_1LF1RE_0RD1RD_0LA1LA"]
    [⟨G45_0_2.cert.first, G45_0_2.cert.second, G45_0_2.WeightedTransfer⟩,
     ⟨G45_1_0.cert.first, G45_1_0.cert.second, G45_1_0.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
