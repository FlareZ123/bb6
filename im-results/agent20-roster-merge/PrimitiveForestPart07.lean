import PrimitiveForestCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

def group295 : GroupReduction weightedP := identity weightedP ["1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---", "1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA---"]

def group296 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD"]

def group297 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---0LB", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---0LB", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---", "1RB---_0RC1RC_1LD0RD_0LE0LF_1RA0LB_1RB1LE", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---1LD", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---", "1RB---_0RC1RC_1LD0RD_0LE0LF_1RA1LD_1RB1LE"]
    ["1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---0LB", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---0LB", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---", "1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---1LD", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---"]
    [
      ⟨"1RB---_0RC1RC_1LD0RD_0LE0LF_1RA0LB_1RB1LE", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF0LB_1RB---", edge_g297_f4_t3_WeightedTransfer⟩,
      ⟨"1RB---_0RC1RC_1LD0RD_0LE0LF_1RA1LD_1RB1LE", "1RB1LE_0RC1RC_1LD0RD_0LE0LA_1RF1LD_1RB---", edge_g297_f7_t6_WeightedTransfer⟩
    ] (by decide)

def group298 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LA---"]

def group299 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC"]

def group300 : GroupReduction weightedP := identity weightedP ["1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF"]

def group301 : GroupReduction weightedP := identity weightedP ["1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA"]

def group302 : GroupReduction weightedP := identity weightedP ["1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE", "1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC", "1RB0LC_1RC---_0RD1RD_1LE0RE_0LA0LF_1RC1LA", "1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---0LC", "1RB1LE_1RC---_0RD1RD_1LE0RE_0LA0LF_1RC1LA", "1RB0LC_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE"]

def group303 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC", "1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_0RB1RA"]
    ["1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_0RB1RA"]
    [
      ⟨"1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC", "1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_0RB1RA", edge_g303_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group304 : GroupReduction weightedP := identity weightedP ["1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF"]

def group305 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---"]

def group306 : GroupReduction weightedP := identity weightedP ["1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA"]

def group307 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD"]

def group308 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---"]

def group309 : GroupReduction weightedP := identity weightedP ["1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD"]

def group310 : GroupReduction weightedP := identity weightedP ["1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---", "1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RB1LD_1RC---", "1RB0LD_0LB1RC_1RD---_1LA0LE_0LF0RA_0RC1LE", "1RB0LC_1RC1RF_1LA0LD_0LE0RA_0RF1LD_1RC---"]

def group311 : GroupReduction weightedP := identity weightedP ["1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD"]

def group312 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB"]

def group313 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---", "1RB---_0RC0RE_0RD0RA_1LD1LE_1RB1LF_0LE0LF", "1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---"]
    ["1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---", "1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---"]
    [
      ⟨"1RB---_0RC0RE_0RD0RA_1LD1LE_1RB1LF_0LE0LF", "1RB1LE_0RC0RA_0RD0RF_1LD1LA_0LA0LE_1RB---", weightedTransfer_g313_i1⟩
    ] (by decide)

def group314 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"]

def group315 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---", "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---", "1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RE", "1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RA"]
    ["1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---", "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---"]
    [
      ⟨"1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RA", "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---", edge_g315_f3_t0_WeightedTransfer⟩,
      ⟨"1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RE", "1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RA_1RB---", edge_g315_f2_t1_WeightedTransfer⟩
    ] (by decide)

def group316 : GroupReduction weightedP := identity weightedP ["1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC"]

def group317 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC", "1RB0RB_1LC1RE_1LD1LC_1RB0RF_1RD1RA_---0LC"]
    ["1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC"]
    [
      ⟨"1RB0RB_1LC1RE_1LD1LC_1RB0RF_1RD1RA_---0LC", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC", edge_g317_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group318 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---", "1RB1RF_1RC0LD_1LB0RE_1RB0LB_1RA1RE_1LD---"]
    ["1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---"]
    [
      ⟨"1RB1RF_1RC0LD_1LB0RE_1RB0LB_1RA1RE_1LD---", "1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---", edge_g318_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group319 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---"]

def group320 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---", "1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_1RE---"]
    ["1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---"]
    [
      ⟨"1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_1RE---", "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---", edge_g320_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group321 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---"]

def group322 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE", "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RD1LE", "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RD1LE", "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE", "1RB---_1LC0LE_1RD0LB_0LD1RA_0LF0RC_0RA1LE", "1RB0RD_1LC0LE_1RA0LB_0LC---_0LF0RC_0RA1LE"]
    ["1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE", "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE", "1RB---_1LC0LE_1RD0LB_0LD1RA_0LF0RC_0RA1LE", "1RB0RD_1LC0LE_1RA0LB_0LC---_0LF0RC_0RA1LE"]
    [
      ⟨"1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RD1LE", "1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE", edge_g322_f2_t0_WeightedTransfer⟩,
      ⟨"1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RD1LE", "1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RA1LE", weightedTransfer_g322_i1⟩
    ] (by decide)

def group323 : GroupReduction weightedP := identity weightedP ["1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF"]

def group324 : GroupReduction weightedP := identity weightedP ["1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC"]

def group325 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE"]

def group326 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB", "1RB1RF_1LC0RA_1RB1LD_0LE---_1LB1LE_0LC0RB"]
    ["1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB"]
    [
      ⟨"1RB1RF_1LC0RA_1RB1LD_0LE---_1LB1LE_0LC0RB", "1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB", edge_g326_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group327 : GroupReduction weightedP := identity weightedP ["1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---"]

def group328 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA", "1RB1RF_1RC1RE_1LD---_1RF0LE_0RA1LD_1RA0LF", "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA", "1RB1RF_1RC1RD_1LB---_0RA1LE_1RF0LD_1RA0LF"]
    ["1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA", "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA"]
    [
      ⟨"1RB1RF_1RC1RE_1LD---_1RF0LE_0RA1LD_1RA0LF", "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA", edge_g328_f1_t0_WeightedTransfer⟩,
      ⟨"1RB1RF_1RC1RD_1LB---_0RA1LE_1RF0LD_1RA0LF", "1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA", edge_g328_f3_t2_WeightedTransfer⟩
    ] (by decide)

def group329 : GroupReduction weightedP := identity weightedP ["1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB"]

def group330 : GroupReduction weightedP := identity weightedP ["1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---"]

def group331 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB", "1RB1LA_1LC0RE_1LF1LD_1RE0LC_1RA1RE_---0LD"]

def group332 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB"]

def group333 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF", "1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF", "1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF", "1RB0LB_1RC1LC_1LD1RE_---0LA_1RB0RF_1RA0LF"]
    ["1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF", "1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF", "1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF"]
    [
      ⟨"1RB0LB_1RC1LC_1LD1RE_---0LA_1RB0RF_1RA0LF", "1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF", edge_g333_f3_t2_WeightedTransfer⟩
    ] (by decide)

def group334 : GroupReduction weightedP := identity weightedP ["1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE"]

def group335 : GroupReduction weightedP := identity weightedP ["1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF"]

def group337 : GroupReduction weightedP := identity weightedP ["1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LA---", "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LA---", "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF1RB_0LA0RB", "1RB0LB_0RC0LF_1LD1RE_0LA---_0RF0RD_0LA0RB", "1RB0LE_0RC---_1LD1RF_0LA0RE_0RC0LD_0RD1RB", "1RB0LB_0RC0LD_1LD1RE_0LA---_0RF0RD_0LA0RB", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_0RC---", "1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD0RF_0LE---"]

def group338 : GroupReduction weightedP := identity weightedP ["1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---"]

def group339 : GroupReduction weightedP := identity weightedP ["1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---"]

def group340 : GroupReduction weightedP := identity weightedP ["1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC"]

def group341 : GroupReduction weightedP := identity weightedP ["1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_0RA1LC_1RA1LE_1RF0LD_---0RE"]

def group342 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---"]

def group343 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---"]

def part07 : List (GroupReduction weightedP) := [group295, group296, group297, group298, group299, group300, group301, group302, group303, group304, group305, group306, group307, group308, group309, group310, group311, group312, group313, group314, group315, group316, group317, group318, group319, group320, group321, group322, group323, group324, group325, group326, group327, group328, group329, group330, group331, group332, group333, group334, group335, group337, group338, group339, group340, group341, group342, group343]
theorem part07_original_count : (original weightedP part07).length = 96 := by decide
theorem part07_selected_count : (selected weightedP part07).length = 81 := by decide

end BB6.RosterPrimitive
