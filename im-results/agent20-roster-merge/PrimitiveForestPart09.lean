import PrimitiveForestCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

def group393 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB"]

def group394 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA"]

def group395 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LE---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---", "1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_1RB1RA"]
    ["1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LE---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---"]
    [
      ⟨"1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_1RB1RA", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RB---", edge_g395_f3_t2_WeightedTransfer⟩
    ] (by decide)

def group396 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC", "1RB1RE_1LC0RA_1RA0LD_1LC0LE_0LF0RA_---1RC"]

def group397 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---"]

def group398 : GroupReduction weightedP := identity weightedP ["1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA"]

def group399 : GroupReduction weightedP := identity weightedP ["1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA", "1RB0LE_0RC1RC_0RD1LA_1LD0LA_0LF1LC_---1RD", "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC"]

def group400 : GroupReduction weightedP := identity weightedP ["1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"]

def group401 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---"]

def group402 : GroupReduction weightedP := identity weightedP ["1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB"]

def group403 : GroupReduction weightedP := identity weightedP ["1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA"]

def group404 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE"]

def group405 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC", "1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---1RC"]

def group406 : GroupReduction weightedP := identity weightedP ["1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"]

def group407 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---"]

def group408 : GroupReduction weightedP := identity weightedP ["1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD"]

def group409 : GroupReduction weightedP := identity weightedP ["1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA", "1RB0LD_0RC1LF_1LD1RC_1LE0RF_---1LA_1LF0LA"]

def group410 : GroupReduction weightedP := identity weightedP ["1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE", "1RB1LE_1RC1RA_0LD0LB_1LE1LD_1RF0LA_---0RE"]

def group411 : GroupReduction weightedP := identity weightedP ["1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB", "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1RF1LB"]

def group412 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---"]

def group413 : GroupReduction weightedP := identity weightedP ["1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA"]

def group414 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF", "1RB1RC_1LA---_0RE1LD_1RF0LC_1RA1RF_1RE0LF"]

def group415 : GroupReduction weightedP := identity weightedP ["1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA"]

def group416 : GroupReduction weightedP := identity weightedP ["1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA"]

def group417 : GroupReduction weightedP := identity weightedP ["1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---"]

def group418 : GroupReduction weightedP := identity weightedP ["1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB", "1RB1LA_1LC0RF_---0LD_1RE0LE_1LA0LB_1RA1RF"]

def group419 : GroupReduction weightedP := identity weightedP ["1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD"]

def group420 : GroupReduction weightedP := identity weightedP ["1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB"]

def group421 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF", "1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF", "1RB0LE_1RC---_1RD1RC_1LA0RA_0RB0LF_1RD1LF", "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---", "1RB1LA_1LC0RC_1RE0LD_0RE0LA_1RF---_1RB1RF", "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---", "1RB0LE_0RC1RB_1LC1RD_0RF0LA_0RD1LE_1LA---", "1RB---_0LC1LB_1RC1LD_1LA0RE_1LB0RF_0LD1RF"]
    ["1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF", "1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF", "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---", "1RB0LE_0RC1RB_1LC1RD_0RF0LA_0RD1LE_1LA---"]
    [
      ⟨"1RB0LE_1RC---_1RD1RC_1LA0RA_0RB0LF_1RD1LF", "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF", edge_g421_f2_t0_WeightedTransfer⟩,
      ⟨"1RB1LA_1LC0RC_1RE0LD_0RE0LA_1RF---_1RB1RF", "1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF", edge_g421_f4_t0_WeightedTransfer⟩,
      ⟨"1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---", "1RB---_0RC1RB_1LC1RD_1RA0LE_1RB0LF_0RD1LF", edge_g421_f5_t1_WeightedTransfer⟩,
      ⟨"1RB---_0LC1LB_1RC1LD_1LA0RE_1LB0RF_0LD1RF", "1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1LB---", edge_g421_f7_t3_WeightedTransfer⟩
    ] (by decide)

def group422 : GroupReduction weightedP := identity weightedP ["1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF", "1RB0LB_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF"]

def group423 : GroupReduction weightedP := identity weightedP ["1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---"]

def group424 : GroupReduction weightedP := identity weightedP ["1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE", "1RB0RA_1LC0LB_1RD0LB_0RA0RE_1RF---_0RD0RC", "1RB0LF_1LC0LB_1RD0LB_0RA0RE_1RF---_0RD0RC", "1RB0LD_0RC0RE_1RD0RC_1LA0LD_1RF---_0RB0RA", "1RB0LD_0RC0RE_1RD0LF_1LA0LD_1RF---_0RB0RA", "1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0LF"]

def group425 : GroupReduction weightedP := identity weightedP ["1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB", "1RB1RA_1LC0LC_0LE0RD_1LF1LB_1LD0LC_0RA---", "1RB1RD_0LC---_1LD1LC_1RE0RE_0RF0LA_1RA0RE", "1RB0RB_0RC0LD_1RD0RB_1RE1RA_0LF---_1LA1LF"]

def group426 : GroupReduction weightedP := identity weightedP ["1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---"]

def group427 : GroupReduction weightedP := identity weightedP ["1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB"]

def group428 : GroupReduction weightedP := identity weightedP ["1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA", "1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA0RF"]

def group429 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LA---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LD---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RA---"]

def group430 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD"]

def group431 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"]

def group432 : GroupReduction weightedP := identity weightedP ["1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB"]

def group433 : GroupReduction weightedP := identity weightedP ["1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF"]

def group434 : GroupReduction weightedP := identity weightedP ["1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD"]

def group435 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE"]

def group436 : GroupReduction weightedP := identity weightedP ["1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF"]

def group437 : GroupReduction weightedP := identity weightedP ["1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB", "1RB1RA_1RC1LB_1LD0RA_1LC0LE_---0LF_1RD0LB", "1RB1RA_1RC1LB_1LD0RA_1RA0LE_---0LF_0RD0LB", "1RB1RA_1RC1LB_1LD0RA_0RA0LE_---0LF_0RC0LB"]

def group438 : GroupReduction weightedP := identity weightedP ["1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC"]

def group439 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB"]

def group440 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---"]

def part09 : List (GroupReduction weightedP) := [group393, group394, group395, group396, group397, group398, group399, group400, group401, group402, group403, group404, group405, group406, group407, group408, group409, group410, group411, group412, group413, group414, group415, group416, group417, group418, group419, group420, group421, group422, group423, group424, group425, group426, group427, group428, group429, group430, group431, group432, group433, group434, group435, group436, group437, group438, group439, group440]
theorem part09_original_count : (original weightedP part09).length = 83 := by decide
theorem part09_selected_count : (selected weightedP part09).length = 78 := by decide

end BB6.RosterPrimitive
