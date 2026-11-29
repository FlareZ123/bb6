import PrimitiveForestCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

def group490 : GroupReduction weightedP := identity weightedP ["1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE"]

def group491 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---", "1RB---_1LC0RD_0LD0LC_1RE0LF_0RF0RA_1RB0RC", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LE---"]
    ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LE---"]
    [
      ⟨"1RB---_1LC0RD_0LD0LC_1RE0LF_0RF0RA_1RB0RC", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RB---", weightedTransfer_g491_i1⟩
    ] (by decide)

def group492 : GroupReduction weightedP := identity weightedP ["1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF"]

def group493 : GroupReduction weightedP := identity weightedP ["1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB", "1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB"]

def group494 : GroupReduction weightedP := identity weightedP ["1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB"]

def group495 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---"]

def group496 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---"]

def group497 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC", "1RB1RE_1LC0LD_0RB0LB_0RE0LB_1RF---_0RA1RC", "1RB1RF_1LC0LC_0RD0LB_1LC1RE_0RA1RC_1RE---", "1RB1RF_1LC0LC_0RD0LB_1RE1RE_0RA1RC_1RE---", "1RB1RD_1LC0LC_0RD0LB_1RF1LE_0RB---_0RA1RC", "1RB1RF_1LC0LC_0RD0LB_1RE0LC_0RA1RC_1RE---"]

def group498 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---"]

def group499 : GroupReduction weightedP := identity weightedP ["1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---"]

def group500 : GroupReduction weightedP := identity weightedP ["1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF", "1RB0RA_1RC0RE_1RD1LF_1LE---_1RA0LF_1LE1LF"]

def group501 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD"]

def group502 : GroupReduction weightedP := identity weightedP ["1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF"]

def group503 : GroupReduction weightedP := identity weightedP ["1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA"]

def group504 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD"]

def group505 : GroupReduction weightedP := identity weightedP ["1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"]

def group506 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---", "1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0LA---", "1RB1RE_1LC1RF_1LA0LD_1LE1RD_0RA0LC_0RA---"]

def group507 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA", "1RB1RE_1LC1LB_1LE0LD_1RA1LC_0RF1RA_---1RA"]

def group508 : GroupReduction weightedP := identity weightedP ["1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD"]

def group509 : GroupReduction weightedP := identity weightedP ["1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA"]

def group510 : GroupReduction weightedP := identity weightedP ["1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA"]

def group511 : GroupReduction weightedP := identity weightedP ["1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB", "1RB1LD_0RC1LE_1RD0LA_1RE0RC_1LF0LC_---1LB"]

def group512 : GroupReduction weightedP := identity weightedP ["1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD"]

def group513 : GroupReduction weightedP := identity weightedP ["1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB"]

def group514 : GroupReduction weightedP := identity weightedP ["1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD"]

def group515 : GroupReduction weightedP := identity weightedP ["1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC"]

def part11 : List (GroupReduction weightedP) := [group490, group491, group492, group493, group494, group495, group496, group497, group498, group499, group500, group501, group502, group503, group504, group505, group506, group507, group508, group509, group510, group511, group512, group513, group514, group515]
theorem part11_original_count : (original weightedP part11).length = 40 := by decide
theorem part11_selected_count : (selected weightedP part11).length = 39 := by decide

end BB6.RosterPrimitive
