import MacroWeighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMacro
open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6.Coverage BB6Coverage
open BB6.RosterMerge (literal)

namespace G31_6_5
def cert : Certificate := ⟨"1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RD_1LA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---", false, false, 48, 50, 2, 16, [
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,198,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,132,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,101,101,101,101,33,33,33,33,33,33,33,33,33,33,33,33,101,101,101,101 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,134,68,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,66,66,66,66,33,33,33,33,98,98,98,98,33,33,33,33,66,66,66,66,134,134,33,33,98,98,98,98 ]⟩,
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
#print axioms WeightedTransfer
end G31_6_5

namespace G31_17_5
def cert : Certificate := ⟨"1RB---_1LC0RF_0RA0LD_1LE1LF_1RB0LF_0LC0RA", "1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1RF_0RB---", false, true, 3, 8, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,167,165,99,98,98,33,33,33,33,165,99,98,98,33,33,33,33,165,99,98,98,33,33,33,33,165,99,98,98 ]⟩,
  none,
  none,
  none,
  some ⟨1, [99,99,99,99,33,33,167,167,66,66,66,66,33,33,134,134,99,99,99,99,33,33,167,167,66,66,66,66,33,33,134,134 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [165,165,66,66,134,134,134,134,132,132,66,66,66,66,66,66,165,165,66,66,101,101,101,101,132,132,66,66,66,66,66,66 ]⟩,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 0 root (by decide) (by decide) h
#print axioms WeightedTransfer
end G31_17_5

namespace G31_22_4
def cert : Certificate := ⟨"1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_1LC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0RE---", false, false, 24, 26, 2, 16, [
  some ⟨1, [33,33,33,33,66,66,66,66,33,33,33,33,98,98,98,98,33,33,33,33,66,66,66,66,134,134,33,33,98,98,98,98 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,101,101,101,101,33,33,33,33,33,33,33,33,33,33,33,33,101,101,101,101 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,198,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,68,68,66,66,33,33,33,33,134,68,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,132,33,33,33,33,33,33,33 ]⟩,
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
#print axioms WeightedTransfer
end G31_22_4

namespace G265_8_0
def cert : Certificate := ⟨"1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC", "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", false, false, 0, 0, 2, 16, [
  some ⟨1, [33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [70,70,132,132,33,33,33,33,70,70,132,132,33,33,33,33,70,70,132,132,33,33,33,33,70,70,132,132,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,66,66,98,98,33,33,33,33,66,66,98,98,33,33,33,33,66,66,98,98,33,33,33,33,66,66,98,98 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 0 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 0 1 root (by decide) (by decide) h
#print axioms WeightedTransfer
end G265_8_0

namespace G297_6_0
def cert : Certificate := ⟨"1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD", false, false, 5, 7, 2, 16, [
  some ⟨1, [167,33,167,33,98,98,66,66,33,33,33,33,98,98,66,66,33,33,33,33,98,98,66,66,33,33,33,33,98,98,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,66,33,233,66,233,99,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [233,99,68,68,33,66,33,33,99,99,68,68,33,33,33,33,99,99,68,68,33,66,33,33,99,99,68,68,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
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
#print axioms WeightedTransfer
end G297_6_0

namespace G337_2_0
def cert : Certificate := ⟨"1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LA---", "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---", false, false, 88, 90, 2, 16, [
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,99,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,35,35,35,35,33,33,33,33,98,98,98,98,33,33,33,33,35,35,35,35,33,33,33,33,98,98,98,98 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
#print axioms WeightedTransfer
end G337_2_0

namespace G337_3_0
def cert : Certificate := ⟨"1RB0LB_0RC0LD_1LD1RE_0LA---_0RF1RB_0LA0RB", "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---", false, false, 88, 90, 2, 16, [
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,132,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,35,35,35,35,33,33,33,33,98,98,98,98,33,33,33,33,35,35,35,35,33,33,33,33,98,98,98,98 ]⟩,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 2 2 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 2 2 root (by decide) (by decide) h
#print axioms WeightedTransfer
end G337_3_0

namespace G354_5_3
def cert : Certificate := ⟨"1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF", "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF", false, false, 1, 4, 2, 16, [
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨2, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  some ⟨2, [99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33,99,99,99,99,33,33,33,33,66,66,66,66,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨2, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨2, [163,99,66,66,33,33,33,33,163,99,66,66,33,33,33,33,163,99,66,66,33,33,33,33,163,99,66,66,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 0 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 0 root (by decide) (by decide) h
#print axioms WeightedTransfer
end G354_5_3

namespace G497_0_1
def cert : Certificate := ⟨"1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC", "1RB1RE_1LC0LD_0RB0LB_0RE0LB_1RF---_0RA1RC", false, false, 26, 30, 2, 16, [
  some ⟨1, [33,33,33,33,66,66,66,66,33,33,33,33,98,98,98,98,33,33,33,33,66,66,66,66,33,33,33,33,98,98,98,98 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66,33,33,33,33,99,99,66,66 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [70,70,70,70,33,33,33,33,132,132,132,132,33,33,33,33,70,70,70,70,33,33,33,33,132,132,132,132,33,33,33,33 ]⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  some ⟨1, [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33 ]⟩]⟩
theorem rules : RulesCheck cert := by decide
theorem root : RootCheck cert 1 1 := by decide
theorem WeightedTransfer (B : Nat)
    (h : WeightedBound B (toAgent8Machine (literal cert.second))) :
    WeightedBound B (toAgent8Machine (literal cert.first)) :=
  certificate_weighted_bound cert rules B 1 1 root (by decide) (by decide) h
#print axioms WeightedTransfer
end G497_0_1

end BB6.RosterMacro
