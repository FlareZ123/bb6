import PrimitiveForestCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

def group441 : GroupReduction weightedP := identity weightedP ["1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---"]

def group442 : GroupReduction weightedP := identity weightedP ["1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC"]

def group443 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD"]

def group444 : GroupReduction weightedP := identity weightedP ["1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---", "1RB---_1RC---_1RD1LC_1LE1RF_1LC0LE_1RA0RD", "1RB1RA_1RC---_1RD1LC_1LE1RF_1LC0LE_1LA0RD", "1RB---_1LC0LE_0LA1LD_1LE1RD_1RF1LB_1RD0RF", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LC_1RA---"]

def group445 : GroupReduction weightedP := identity weightedP ["1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC"]

def group446 : GroupReduction weightedP := identity weightedP ["1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD"]

def group447 : GroupReduction weightedP := identity weightedP ["1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE", "1RB1RE_0LC0RE_1RD1LC_---1LA_1RA0LF_0RC1LE"]

def group448 : GroupReduction weightedP := identity weightedP ["1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---"]

def group449 : GroupReduction weightedP := identity weightedP ["1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE"]

def group450 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LB---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1LD---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_0RB---", "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0LA_1LD---"]

def group451 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---"]

def group452 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA", "1RB1LD_1RC0LF_1LA0RA_0RC0LE_1LA0LC_---1LB"]
    ["1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA"]
    [
      ⟨"1RB1LD_1RC0LF_1LA0RA_0RC0LE_1LA0LC_---1LB", "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA", edge_g452_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group453 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC"]

def group454 : GroupReduction weightedP := identity weightedP ["1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA"]

def group455 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA", "1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RE0RA", "1RB1RC_1LC1LA_0RE1LD_1LA0LB_---1RF_1RA0RF"]
    ["1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA", "1RB1RC_1LC1LA_0RE1LD_1LA0LB_---1RF_1RA0RF"]
    [
      ⟨"1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RE0RA", "1RB1RC_1LC1LA_0RE1LD_1LA0LB_---1RF_1RA0RF", edge_g455_f2_t1_WeightedTransfer⟩
    ] (by decide)

def group456 : GroupReduction weightedP := identity weightedP ["1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC"]

def group457 : GroupReduction weightedP := identity weightedP ["1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE"]

def group458 : GroupReduction weightedP := identity weightedP ["1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---"]

def group459 : GroupReduction weightedP := identity weightedP ["1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE"]

def group460 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---"]

def group461 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---"]

def group462 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC", "1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC", "1RB1LF_1LC1RD_0LE1LA_1RB0RB_---1LD_1LA0LC"]
    ["1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC", "1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC"]
    [
      ⟨"1RB1LF_1LC1RD_0LE1LA_1RB0RB_---1LD_1LA0LC", "1RB0RB_1LC1RA_0LE1LD_1RB1LF_---1LA_1LD0LC", edge_g462_f2_t1_WeightedTransfer⟩
    ] (by decide)

def group463 : GroupReduction weightedP := identity weightedP ["1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC"]

def group464 : GroupReduction weightedP := identity weightedP ["1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA"]

def group465 : GroupReduction weightedP := identity weightedP ["1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---"]

def group466 : GroupReduction weightedP := identity weightedP ["1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC"]

def group467 : GroupReduction weightedP := identity weightedP ["1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA"]

def group468 : GroupReduction weightedP := identity weightedP ["1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE"]

def group469 : GroupReduction weightedP := identity weightedP ["1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", "1RB1RE_0LC0RE_1LD1LB_1RE0LF_1RC0RA_1LC---", "1RB1RB_0LC0RE_1LD1LB_1RE1LF_1RC0RA_1LC---", "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0LC---"]

def group470 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---"]

def group471 : GroupReduction weightedP := identity weightedP ["1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---"]

def group472 : GroupReduction weightedP := identity weightedP ["1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE"]

def group473 : GroupReduction weightedP := identity weightedP ["1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE"]

def group474 : GroupReduction weightedP := identity weightedP ["1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE"]

def group475 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---", "1RB0LC_1LA1RF_1LD1RF_1LE0LA_0RB---_0RA1RE"]

def group476 : GroupReduction weightedP := identity weightedP ["1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"]

def group477 : GroupReduction weightedP := identity weightedP ["1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LB_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0RB_1RA---"]

def group478 : GroupReduction weightedP := identity weightedP ["1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---", "1RB1LD_1RC0RB_1LA1RC_1LE0LA_0LF1LC_1RD---", "1RB1LD_1RC0RB_1LA1RC_1RE0LA_1LF1LE_1LC---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1LA_1RA---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LD_1RA---"]

def group479 : GroupReduction weightedP := identity weightedP ["1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA"]

def group480 : GroupReduction weightedP := identity weightedP ["1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB"]

def group481 : GroupReduction weightedP := identity weightedP ["1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"]

def group482 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LE---", "1RB0LC_0RC1RE_1RD0RF_0LB0RA_1LF---_0LA0LF", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LC---"]

def group483 : GroupReduction weightedP := identity weightedP ["1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA", "1RB0LA_1RC---_0LD1RD_0RB0RE_0RF1RC_1LF0LA"]

def group484 : GroupReduction weightedP := identity weightedP ["1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA"]

def group486 : GroupReduction weightedP := identity weightedP ["1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA"]

def group487 : GroupReduction weightedP := identity weightedP ["1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB"]

def group488 : GroupReduction weightedP := identity weightedP ["1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD"]

def group489 : GroupReduction weightedP := identity weightedP ["1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD"]

def part10 : List (GroupReduction weightedP) := [group441, group442, group443, group444, group445, group446, group447, group448, group449, group450, group451, group452, group453, group454, group455, group456, group457, group458, group459, group460, group461, group462, group463, group464, group465, group466, group467, group468, group469, group470, group471, group472, group473, group474, group475, group476, group477, group478, group479, group480, group481, group482, group483, group484, group486, group487, group488, group489]
theorem part10_original_count : (original weightedP part10).length = 77 := by decide
theorem part10_selected_count : (selected weightedP part10).length = 74 := by decide

end BB6.RosterPrimitive
