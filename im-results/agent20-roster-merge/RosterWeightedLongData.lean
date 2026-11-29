import RosterWeightedLongCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

/-- Exact 23 root collision at 3864/5744 ordinary steps. -/
def long_g23_i2_w : Witness :=
  ⟨"1RB0LE_1RC1RA_0RD---_1RE0RE_1LA0LF_1LD1RC", "1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB",
   [2,0,15,3,22,11,18,9,20,13,13,16], [3,5,0,1,2,4], [5,0,1,2,3,4], true, true, 3864, 5744⟩
def long_g23_i2_common : RelCfg := longCfg 2 12297829382473034410 64 137438953466 37

/-- Exact 200 root collision at 2128/3135 ordinary steps. -/
def long_g200_i3_w : Witness :=
  ⟨"1RB0LC_0RC1RF_1RD0LE_1LC1RB_1LA1RB_0RD---", "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---",
   [2,15,16,11,4,0,20,13,24,13,13,8], [5,0,1,3,4,2], [3,1,0,4,5,2], true, false, 2128, 3135⟩
def long_g200_i3_common : RelCfg := longCfg 1 2 2 4611042647052049261 62

/-- Exact 200 root collision at 2140/3149 ordinary steps. -/
def long_g200_i1_w : Witness :=
  ⟨"1RB0RE_0LC---_1RE1LD_0LE1LB_1LC0RF_1RA1LD", "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1RF0RB_0LA---",
   [2,15,16,11,4,0,20,13,24,13,21,8], [5,2,3,0,1,4], [3,1,0,4,5,2], false, false, 2140, 3149⟩
def long_g200_i1_common : RelCfg := longCfg 1 2 2 4611042647052049261 62

end BB6.RosterMerge
