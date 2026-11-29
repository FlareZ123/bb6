import PrimitiveForestCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

def group245 : GroupReduction weightedP := identity weightedP ["1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC"]

def group246 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---", "1RB0LE_1RC1RB_1RD0RA_1RE1LC_0LA0RF_1LE---"]
    ["1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---"]
    [
      ⟨"1RB0LE_1RC1RB_1RD0RA_1RE1LC_0LA0RF_1LE---", "1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---", edge_g246_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group248 : GroupReduction weightedP := identity weightedP ["1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB", "1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---0RA"]

def group249 : GroupReduction weightedP := identity weightedP ["1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD"]

def group250 : GroupReduction weightedP := identity weightedP ["1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA"]

def group251 : GroupReduction weightedP := identity weightedP ["1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD"]

def group252 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---", "1RB---_0RC1RA_1RD0RE_1LE0RF_0LF0LE_1RB0LC"]
    ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---"]
    [
      ⟨"1RB---_0RC1RA_1RD0RE_1LE0RF_0LF0LE_1RB0LC", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---", edge_g252_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group253 : GroupReduction weightedP := identity weightedP ["1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB"]

def group254 : GroupReduction weightedP := identity weightedP ["1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD"]

def group255 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD", "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1RB---"]
    ["1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD"]
    [
      ⟨"1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1RB---", "1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD", edge_g255_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group256 : GroupReduction weightedP := identity weightedP ["1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---"]

def group257 : GroupReduction weightedP := identity weightedP ["1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---"]

def group258 : GroupReduction weightedP := identity weightedP ["1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF"]

def group259 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD", "1RB1RE_1LC1RF_1LA0LD_1LE1LE_0RA0LC_1RA---"]
    ["1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD"]
    [
      ⟨"1RB1RE_1LC1RF_1LA0LD_1LE1LE_0RA0LC_1RA---", "1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD", edge_g259_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group260 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---", "1RB0LC_1LC1RF_1LE0LD_1LC0RE_1RD0RA_0RD---"]
    ["1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---"]
    [
      ⟨"1RB0LC_1LC1RF_1LE0LD_1LC0RE_1RD0RA_0RD---", "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---", edge_g260_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group261 : GroupReduction weightedP := identity weightedP ["1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---"]

def group262 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---"]

def group263 : GroupReduction weightedP := identity weightedP ["1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB", "1RB0RB_1LB0LC_1RD1LC_1RE0RA_1RF1RA_---0LA"]

def group264 : GroupReduction weightedP := identity weightedP ["1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB"]

def group265 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---", "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---", "1RB---_0RC1RE_1RD1RA_1LE0LF_0RD0LD_0RA0LD", "1RB1LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RD---", "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1LE1RB", "1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC", "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---", "1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC", "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB1RB", "1RB0LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RA---", "1RB1RB_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---", "1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB0LE", "1RB0LE_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---", "1RB0RB_0LC0RA_1RB1LD_0LE1LB_1LA1LF_1LD---"]
    ["1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---", "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---", "1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC", "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---", "1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC"]
    [
      ⟨"1RB---_0RC1RE_1RD1RA_1LE0LF_0RD0LD_0RA0LD", "1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD", edge_g265_f3_t0_WeightedTransfer⟩,
      ⟨"1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB1RB", "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---", edge_g265_f9_t1_WeightedTransfer⟩,
      ⟨"1RB1RB_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---", "1RB0RB_0LC0RA_1LD1LD_0LE1LB_1LA1LF_1LD---", edge_g265_f11_t1_WeightedTransfer⟩,
      ⟨"1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1RB0LE", "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---", edge_g265_f12_t2_WeightedTransfer⟩,
      ⟨"1RB0LE_0RC1RE_1RD1RF_1LE0LE_0RA0LD_1RB---", "1RB0RB_0LC0RA_1LD0RB_0LE1LB_1LA1LF_1LD---", edge_g265_f13_t2_WeightedTransfer⟩,
      ⟨"1RB1LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RD---", "1RB0RB_0LC0RA_1LE1RD_0LA---_0LF1LB_1LA1LC", edge_g265_f6_t4_WeightedTransfer⟩,
      ⟨"1RB---_0RC1RE_1RD1RA_1LE0LE_0RF0LD_1LE1RB", "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---", edge_g265_f7_t5_WeightedTransfer⟩,
      ⟨"1RB0RB_0LC0RA_1RB1LD_0LE1LB_1LA1LF_1LD---", "1RB1LC_0LA0RE_0LD1LB_1LE1LF_1RB0RB_1LC---", edge_g265_f14_t7_WeightedTransfer⟩,
      ⟨"1RB0LF_0RC1RE_1RD1RA_1LE0LE_0RA0LD_0RA---", "1RB0RB_0LC0RA_1LE0RD_0LC---_0LF1LB_1LA1LC", edge_g265_f10_t8_WeightedTransfer⟩
    ] (by decide)

def group266 : GroupReduction weightedP := identity weightedP ["1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE"]

def group267 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC", "1RB0LD_0RC1RE_1RD1RF_1LA0LF_1RB---_0RA0LC"]
    ["1RB0LD_0RC1RE_1RD1RF_1LA0LF_1RB---_0RA0LC"]
    [
      ⟨"1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC", "1RB0LD_0RC1RE_1RD1RF_1LA0LF_1RB---_0RA0LC", weightedTransfer_g267_i0⟩
    ] (by decide)

def group268 : GroupReduction weightedP := identity weightedP ["1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE"]

def group269 : GroupReduction weightedP := identity weightedP ["1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE"]

def group270 : GroupReduction weightedP := identity weightedP ["1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD"]

def group271 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA", "1RB0RF_1LC0RA_0LE1LD_1LC---_1LA1LF_0LB0RE"]
    ["1RB0RF_1LC0RA_0LE1LD_1LC---_1LA1LF_0LB0RE"]
    [
      ⟨"1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA", "1RB0RF_1LC0RA_0LE1LD_1LC---_1LA1LF_0LB0RE", edge_g271_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group273 : GroupReduction weightedP := identity weightedP ["1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA"]

def group274 : GroupReduction weightedP := identity weightedP ["1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC"]

def group275 : GroupReduction weightedP := identity weightedP ["1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC"]

def group276 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---", "1RB1RE_1RC0RF_1RD0RE_1LE1LC_1RA0LD_1RE---"]
    ["1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---"]
    [
      ⟨"1RB1RE_1RC0RF_1RD0RE_1LE1LC_1RA0LD_1RE---", "1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---", edge_g276_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group277 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC"]

def group278 : GroupReduction weightedP := identity weightedP ["1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB"]

def group279 : GroupReduction weightedP := identity weightedP ["1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF"]

def group280 : GroupReduction weightedP := identity weightedP ["1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---"]

def group281 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---"]

def group282 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---"]

def group283 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---"]

def group284 : GroupReduction weightedP := identity weightedP ["1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE"]

def group285 : GroupReduction weightedP := identity weightedP ["1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---"]

def group286 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LC---"]

def group287 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---"]

def group288 : GroupReduction weightedP := identity weightedP ["1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---"]

def group289 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---", "1RB1RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_0RC---"]
    ["1RB1RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_0RC---"]
    [
      ⟨"1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---", "1RB1RF_1RC0RE_1LD0RB_1LB0LC_1RA0LD_0RC---", edge_g289_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group290 : GroupReduction weightedP := identity weightedP ["1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB", "1RB1LC_1LC0RD_0LE1LA_0RF1RA_1RD0LA_---0RB"]

def group291 : GroupReduction weightedP := identity weightedP ["1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA", "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA1LF"]

def group292 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---"]

def group293 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---"]

def group294 : GroupReduction weightedP := identity weightedP ["1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB"]

def part06 : List (GroupReduction weightedP) := [group245, group246, group248, group249, group250, group251, group252, group253, group254, group255, group256, group257, group258, group259, group260, group261, group262, group263, group264, group265, group266, group267, group268, group269, group270, group271, group273, group274, group275, group276, group277, group278, group279, group280, group281, group282, group283, group284, group285, group286, group287, group288, group289, group290, group291, group292, group293, group294]
theorem part06_original_count : (original weightedP part06).length = 76 := by decide
theorem part06_selected_count : (selected weightedP part06).length = 58 := by decide

end BB6.RosterPrimitive
