import PrimitiveForestCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

def group344 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---", "1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_1RC---"]
    ["1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---"]
    [
      ⟨"1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_1RC---", "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---", edge_g344_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group345 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RD---", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LB---"]

def group346 : GroupReduction weightedP := identity weightedP ["1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---"]

def group347 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---"]

def group348 : GroupReduction weightedP := identity weightedP ["1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---"]

def group349 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---"]

def group350 : GroupReduction weightedP := identity weightedP ["1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA"]

def group351 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF"]

def group352 : GroupReduction weightedP := identity weightedP ["1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB"]

def group353 : GroupReduction weightedP := identity weightedP ["1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF"]

def group354 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF", "1RB0LC_0LA1RD_1RD1LC_1RE0RF_1RB---_1LB1RF", "1RB1LA_0RC1LD_1LA0RE_1LF0LA_1LD1RE_1LB---", "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF", "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF", "1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF", "1RB1LA_0RC1LE_1LC0RD_1LE1RD_1LF0LA_1LB---", "1RB1LA_0RC1LE_0LC0RD_1LE1RD_1LF0LA_1LB---", "1RB1LA_1RC0RF_1RD---_0LE1RB_0LA0RD_1LD1RF"]
    ["1RB0LC_0LA1RD_1RD1LC_1RE0RF_1RB---_1LB1RF", "1RB1LA_0RC1LD_1LA0RE_1LF0LA_1LD1RE_1LB---", "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF", "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF", "1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF", "1RB1LA_0RC1LE_1LC0RD_1LE1RD_1LF0LA_1LB---", "1RB1LA_0RC1LE_0LC0RD_1LE1RD_1LF0LA_1LB---"]
    [
      ⟨"1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF", "1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF", edge_g354_f3_t0_WeightedTransfer⟩,
      ⟨"1RB1LA_1RC0RF_1RD---_0LE1RB_0LA0RD_1LD1RF", "1RB---_0LC1RE_0LD0RB_1RE1LD_1RA0RF_1LB1RF", edge_g354_f8_t4_WeightedTransfer⟩
    ] (by decide)

def group355 : GroupReduction weightedP := identity weightedP ["1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---"]

def group356 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---", "1RB0LC_1LA1RE_1RD1LD_0RB0LA_1RA1RF_0RA---"]
    ["1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---"]
    [
      ⟨"1RB0LC_1LA1RE_1RD1LD_0RB0LA_1RA1RF_0RA---", "1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---", group356WeightedTransfer⟩
    ] (by decide)

def group357 : GroupReduction weightedP := identity weightedP ["1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA"]

def group358 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD", "1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB0RC"]

def group359 : GroupReduction weightedP := identity weightedP ["1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---"]

def group360 : GroupReduction weightedP := identity weightedP ["1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF"]

def group361 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---", "1RB0LA_1RC1RF_1RD0RA_1LE0RC_1RA0LD_0RD---"]
    ["1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---"]
    [
      ⟨"1RB0LA_1RC1RF_1RD0RA_1LE0RC_1RA0LD_0RD---", "1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---", edge_g361_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group362 : GroupReduction weightedP := identity weightedP ["1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB"]

def group363 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---", "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LB---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RC---"]
    ["1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RC---"]
    [
      ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---", edge_g363_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group364 : GroupReduction weightedP := identity weightedP ["1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF"]

def group365 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---"]

def group366 : GroupReduction weightedP := identity weightedP ["1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF"]

def group367 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA"]

def group368 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE", "1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB", "1RB0LA_1RC1RA_1RD1RF_1LE---_1RA0LF_0RB1LE"]
    ["1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE", "1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB"]
    [
      ⟨"1RB0LA_1RC1RA_1RD1RF_1LE---_1RA0LF_0RB1LE", "1RB---_1LC0RF_1LD0RC_1LE1LC_1LA1LF_0LD1RB", edge_g368_f2_t1_WeightedTransfer⟩
    ] (by decide)

def group369 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---", "1RB0RC_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RA---", "1RB---_1RC0RE_1LD1RF_1LE0LD_0LF0LD_0RB0RA", "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB0RE_1LD---", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RA1LC_1LD---", "1RB---_1RC0RD_1LD1RF_0LF0LE_1LD0LE_0RB0RA", "1RB1LD_1RC0RB_0RD0RB_0LE0LF_1LA0LC_1LE---"]
    ["1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---", "1RB0RC_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RA---", "1RB---_1RC0RE_1LD1RF_1LE0LD_0LF0LD_0RB0RA", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RA1LC_1LD---", "1RB---_1RC0RD_1LD1RF_0LF0LE_1LD0LE_0RB0RA", "1RB1LD_1RC0RB_0RD0RB_0LE0LF_1LA0LC_1LE---"]
    [
      ⟨"1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB0RE_1LD---", "1RB0RA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1LD---", edge_g369_f4_t1_WeightedTransfer⟩
    ] (by decide)

def group370 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC", "1RB1RA_1LC0RA_1RE1LD_1LE0LD_1RF0LB_---1RE"]
    ["1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC"]
    [
      ⟨"1RB1RA_1LC0RA_1RE1LD_1LE0LD_1RF0LB_---1RE", "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC", edge_g370_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group371 : GroupReduction weightedP := identity weightedP ["1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD"]

def group372 : GroupReduction weightedP := identity weightedP ["1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD"]

def group373 : GroupReduction weightedP := identity weightedP ["1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---"]

def group374 : GroupReduction weightedP := identity weightedP ["1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD"]

def group375 : GroupReduction weightedP := identity weightedP ["1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA", "1RB1LE_1RC0RF_0LD---_1RF1LE_0LF1LC_1LD0RA"]

def group376 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---"]

def group377 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE", "1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LC1RE", "1RB0RE_1LC0RA_1LA0LD_0RB---_0RF0LB_0LC1RE", "1RB0RE_1LC0RA_0RC1LD_1LA---_0RF0LB_0LD1RE"]

def group379 : GroupReduction weightedP := identity weightedP ["1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE"]

def group380 : GroupReduction weightedP := identity weightedP ["1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA"]

def group381 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA", "1RB0RE_1LC1LF_1RA1LD_1LB---_1RF1RF_0LB0RA", "1RB0RE_1LC1LF_1RA0LD_1LB---_1RF1RA_0LB0RA", "1RB0RF_1LC1LE_1RA1LD_0RB---_0LB0RA_1RE1LF"]

def group382 : GroupReduction weightedP := identity weightedP ["1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---"]

def group383 : GroupReduction weightedP := identity weightedP ["1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA", "1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0LC_---0RA", "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1RD0LC_---0RA"]

def group384 : GroupReduction weightedP := identity weightedP ["1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF", "1RB---_1LC1LB_1RD0LB_1RE0RD_0RF0RC_1RA1LA"]

def group385 : GroupReduction weightedP := identity weightedP ["1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---"]

def group386 : GroupReduction weightedP := identity weightedP ["1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF", "1RB1RF_1RC---_1RD0RD_1LE1RC_1RA1LE_1RE0LF"]

def group387 : GroupReduction weightedP := identity weightedP ["1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE", "1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_1LE0LA"]

def group388 : GroupReduction weightedP := identity weightedP ["1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA"]

def group389 : GroupReduction weightedP := identity weightedP ["1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC", "1RB1LB_1RC---_1LD1LF_1LE0LD_0LA1RF_1LC0RE", "1RB---_1LC1LF_1LD0LC_0LE1RF_1RA1LA_1LB0RD"]

def group390 : GroupReduction weightedP := identity weightedP ["1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---"]

def group391 : GroupReduction weightedP := identity weightedP ["1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"]

def group392 : GroupReduction weightedP := identity weightedP ["1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---", "1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---"]

def part08 : List (GroupReduction weightedP) := [group344, group345, group346, group347, group348, group349, group350, group351, group352, group353, group354, group355, group356, group357, group358, group359, group360, group361, group362, group363, group364, group365, group366, group367, group368, group369, group370, group371, group372, group373, group374, group375, group376, group377, group379, group380, group381, group382, group383, group384, group385, group386, group387, group388, group389, group390, group391, group392]
theorem part08_original_count : (original weightedP part08).length = 89 := by decide
theorem part08_selected_count : (selected weightedP part08).length = 80 := by decide

end BB6.RosterPrimitive
