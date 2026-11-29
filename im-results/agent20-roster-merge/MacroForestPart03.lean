import MacroForestCore
import MacroPotentialNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)
open BB6.ProofRosterReduction

namespace G70_0_1
def cert : Certificate := ⟨"1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA", "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RA", false, false, 0, 0, 2, 16, [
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
  some ⟨0, [33,33,33,33,134,99,66,66,33,33,33,33,134,99,66,66,33,33,33,33,134,99,66,66,33,33,33,33,134,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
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
end G70_0_1

namespace G70_15_17
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LA---", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G70_15_17

namespace G70_2_18
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---", false, false, 0, 0, 2, 16, [
  some ⟨0, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [33,33,33,33,66,66,66,66,33,33,33,33,103,103,103,103,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99 ]⟩,
  none,
  none,
  none,
  none,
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
end G70_2_18

namespace G70_8_19
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---", "1RB---_1LC0RF_0RA0LD_1LE1LA_0RD0LF_0LC0RF", true, false, 27, 26, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [165,165,66,66,33,33,33,33,132,132,66,66,33,33,33,33,165,165,66,66,33,33,33,33,132,132,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  some ⟨0, [101,101,66,66,99,99,66,66,101,101,66,66,99,99,66,66,101,101,66,66,99,99,66,66,101,101,66,66,99,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 2 root (by decide) (by decide) h
end G70_8_19

namespace G70_23_15
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LF0RA_1LC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---", false, false, 0, 0, 2, 16, [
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
end G70_23_15

namespace G70_24_14
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA", false, false, 0, 0, 2, 16, [
  some ⟨0, [101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33,101,101,101,101,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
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
  some ⟨0, [99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G70_24_14

namespace G70_27_14
def cert : Certificate := ⟨"1RB0LB_0LC0RE_0RE0LD_1LA1LE_1RF---_1LC0RB", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA", false, true, 6, 7, 2, 16, [
  none,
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
  some ⟨0, [33,33,33,33,136,99,66,66,33,33,33,33,136,99,66,66,33,33,33,33,136,99,66,66,33,33,33,33,136,99,66,66 ]⟩,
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G70_27_14

namespace G70_33_14
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G70_33_14

namespace G70_36_8
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---", false, false, 0, 0, 2, 16, [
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
end G70_36_8

namespace G70_37_8
def cert : Certificate := ⟨"1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RF", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---", false, true, 3, 8, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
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
  some ⟨0, [99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [165,165,66,66,33,33,33,33,132,132,66,66,33,33,33,33,165,165,66,66,33,33,33,33,132,132,66,66,33,33,33,33 ]⟩,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 0 root (by decide) (by decide) h
end G70_37_8

namespace G70_38_2
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LD---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---", false, false, 0, 0, 2, 16, [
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
end G70_38_2

namespace G70_16_41
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LE_0LC0RA", false, false, 0, 0, 2, 16, [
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
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
end G70_16_41

namespace G70_42_15
def cert : Certificate := ⟨"1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---", false, false, 1, 1, 2, 16, [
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
end G70_42_15

namespace G70_43_8
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---", false, false, 0, 0, 2, 16, [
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
end G70_43_8

namespace G70_44_15
def cert : Certificate := ⟨"1RB---_0LC0RE_0RE0LD_1LE1LA_1RF0LB_1LC0RB", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---", false, true, 321, 322, 2, 16, [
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
  some ⟨0, [33,33,33,33,66,66,134,99,33,33,33,33,66,66,134,99,33,33,33,33,66,66,134,99,33,33,33,33,66,66,134,99 ]⟩,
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
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 0 root (by decide) (by decide) h
end G70_44_15

namespace G70_45_16
def cert : Certificate := ⟨"1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---", false, false, 0, 0, 2, 16, [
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
end G70_45_16

namespace G70_46_16
def cert : Certificate := ⟨"1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LE---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---", false, false, 1, 1, 3, 24, [
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [132,132,132,132,66,66,66,66,33,33,33,33,33,33,33,33,266,266,266,266,66,66,66,66,33,33,33,33,33,33,33,33,132,132,132,132,66,66,66,66,33,33,33,33,33,33,33,33,165,165,165,165,66,66,66,66,33,33,33,33,33,33,33,33,132,132,132,132,66,66,66,66,33,33,33,33,33,33,33,33,266,266,266,266,66,66,66,66,33,33,33,33,33,33,33,33,132,132,132,132,66,66,66,66,33,33,33,33,33,33,33,33,165,165,165,165,66,66,66,66,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [198,198,198,198,132,132,132,132,33,33,33,33,33,33,33,33,99,99,99,99,99,99,99,99,33,33,33,33,33,33,33,33,198,198,198,198,132,132,132,132,33,33,33,33,33,33,33,33,299,299,299,299,299,299,299,299,33,33,33,33,33,33,33,33,198,198,198,198,132,132,132,132,33,33,33,33,33,33,33,33,99,99,99,99,99,99,99,99,33,33,33,33,33,33,33,33,198,198,198,198,132,132,132,132,33,33,33,33,33,33,33,33,132,132,132,132,132,132,132,132,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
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
end G70_46_16

namespace G70_9_8
def cert : Certificate := ⟨"1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RF", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---", false, true, 3, 8, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [99,99,66,66,99,99,66,66,99,99,66,66,99,99,66,66,99,99,66,66,99,99,66,66,99,99,66,66,99,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨0, [165,165,66,66,33,33,33,33,132,132,66,66,33,33,33,33,165,165,66,66,33,33,33,33,132,132,66,66,33,33,33,33 ]⟩,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 0 root (by decide) (by decide) h
end G70_9_8

def group70 : GroupReduction weightedP :=
  byEdges weightedP ["1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA", "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RA", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LD---", "1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RF", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LF0RA_1LC---", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---", "1RB---_1LC0RF_0RA0LD_1LE1LA_0RD0LF_0LC0RF", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LE---", "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RE", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LF0RA_1LC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LA---", "1RB0LB_0LC0RE_0RE0LD_1LA1LE_1RF---_1LC0RB", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_1LA---", "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1LA---", "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RF", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LD---", "1RB---_1LC0RF_0RA0LD_1LE1LA_0RD0LF_0LC0RA", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LE_0LC0RA", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_1LE---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_1LB---", "1RB---_0LC0RE_0RE0LD_1LE1LA_1RF0LB_1LC0RB", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LC---", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1LE---", "1RB---_0LC0RB_0RE0LD_1LE1LA_1RF0LB_1LC0RB", "1RB0LB_0LC0RB_0RE0LD_1LA1LE_1RF---_1LC0RB", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LA---"]
    ["1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RA", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LC_0LC0RA", "1RB0RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0LA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC0RF_0LE---", "1RB---_1LC0RF_0RA0LD_1LE1LA_0RD0LF_0LC0RF", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC0RF_0LE---", "1RB---_1LC0RF_0RA0LD_1LE1LA_1RB0LF_0LC0RE", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_1LA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_1LA---", "1RB---_1LC0RF_0RA0LD_1LE1LA_0RD0LF_0LC0RA", "1RB1RC_0LA0RE_1LD---_1RF0LE_0RF0LE_0LC0RA", "1RB---_0LC0RB_0RE0LD_1LE1LA_1RF0LB_1LC0RB", "1RB0LB_0LC0RB_0RE0LD_1LA1LE_1RF---_1LC0RB", "1RB0RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0LA---"]
    [⟨G70_0_1.cert.first, G70_0_1.cert.second, G70_0_1.WeightedTransfer⟩,
     ⟨G70_15_17.cert.first, G70_15_17.cert.second, G70_15_17.WeightedTransfer⟩,
     ⟨G70_2_18.cert.first, G70_2_18.cert.second, G70_2_18.WeightedTransfer⟩,
     ⟨G70_8_19.cert.first, G70_8_19.cert.second, G70_8_19.WeightedTransfer⟩,
     ⟨G70_23_15.cert.first, G70_23_15.cert.second, G70_23_15.WeightedTransfer⟩,
     ⟨G70_24_14.cert.first, G70_24_14.cert.second, G70_24_14.WeightedTransfer⟩,
     ⟨G70_27_14.cert.first, G70_27_14.cert.second, G70_27_14.WeightedTransfer⟩,
     ⟨G70_33_14.cert.first, G70_33_14.cert.second, G70_33_14.WeightedTransfer⟩,
     ⟨G70_36_8.cert.first, G70_36_8.cert.second, G70_36_8.WeightedTransfer⟩,
     ⟨G70_37_8.cert.first, G70_37_8.cert.second, G70_37_8.WeightedTransfer⟩,
     ⟨G70_38_2.cert.first, G70_38_2.cert.second, G70_38_2.WeightedTransfer⟩,
     ⟨G70_16_41.cert.first, G70_16_41.cert.second, G70_16_41.WeightedTransfer⟩,
     ⟨G70_42_15.cert.first, G70_42_15.cert.second, G70_42_15.WeightedTransfer⟩,
     ⟨G70_43_8.cert.first, G70_43_8.cert.second, G70_43_8.WeightedTransfer⟩,
     ⟨G70_44_15.cert.first, G70_44_15.cert.second, G70_44_15.WeightedTransfer⟩,
     ⟨G70_45_16.cert.first, G70_45_16.cert.second, G70_45_16.WeightedTransfer⟩,
     ⟨G70_46_16.cert.first, G70_46_16.cert.second, G70_46_16.WeightedTransfer⟩,
     ⟨G70_9_8.cert.first, G70_9_8.cert.second, G70_9_8.WeightedTransfer⟩] (by decide)

end BB6.RosterMacro
