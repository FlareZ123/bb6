import PrimitiveForestCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterPrimitive

open BB6.Agent13BlankDelay BB6.CoverageAdapter BB6Coverage
open BB6.RosterMerge
open BB6.ProofRosterReduction

def group196 : GroupReduction weightedP := identity weightedP ["1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_0LA0RB_1RA---", "1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LB---"]

def group197 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---"]

def group198 : GroupReduction weightedP := identity weightedP ["1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD"]

def group199 : GroupReduction weightedP := identity weightedP ["1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---"]

def group200 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---", "1RB0RE_0LC---_1RE1LD_0LE1LB_1LC0RF_1RA1LD", "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1RF0RB_0LA---", "1RB0LC_0RC1RF_1RD0LE_1LC1RB_1LA1RB_0RD---"]
    ["1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---", "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1RF0RB_0LA---"]
    [
      ⟨"1RB0LC_0RC1RF_1RD0LE_1LC1RB_1LA1RB_0RD---", "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---", long_g200_i3_WeightedTransfer⟩,
      ⟨"1RB0RE_0LC---_1RE1LD_0LE1LB_1LC0RF_1RA1LD", "1RB1LC_1LA0RD_0LB1LF_1RE1LC_1RF0RB_0LA---", long_g200_i1_WeightedTransfer⟩
    ] (by decide)

def group201 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB", "1RB---_0LC1RD_1LD0LC_1RE0LF_0RF0RD_1LC0RA"]
    ["1RB---_0LC1RD_1LD0LC_1RE0LF_0RF0RD_1LC0RA"]
    [
      ⟨"1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB", "1RB---_0LC1RD_1LD0LC_1RE0LF_0RF0RD_1LC0RA", edge_g201_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group202 : GroupReduction weightedP := identity weightedP ["1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD"]

def group203 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD", "1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE", "1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB", "1RB0RE_1RC1RF_1LD1RA_1LB1LD_1RA1LB_---0LE"]
    ["1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE", "1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB"]
    [
      ⟨"1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD", "1RB1LD_1RC1RB_1LA0LF_1LC0LE_1LD1RC_---0RB", edge_g203_f2_t0_WeightedTransfer⟩,
      ⟨"1RB0RE_1RC1RF_1LD1RA_1LB1LD_1RA1LB_---0LE", "1RB1LD_1RC1RB_1LA1LF_1LC0LE_1LD1RC_---0RE", edge_g203_f3_t1_WeightedTransfer⟩
    ] (by decide)

def group204 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---", "1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RC---", "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC1RF_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RA---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RF_0RA---", "1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LB---", "1RB1RF_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RC---"]
    ["1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RC---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RA---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RA---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RF_0RA---", "1RB1RF_1LC0RD_1RE0LD_0RE1LF_0LB0RA_0RC---", "1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_0RC---"]
    [
      ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0RA---", edge_g204_f4_t0_WeightedTransfer⟩,
      ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC1RF_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB1LF_1RC1RF_0RA---", edge_g204_f5_t2_WeightedTransfer⟩,
      ⟨"1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LB---", "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_0RA---", edge_g204_f6_t3_WeightedTransfer⟩
    ] (by decide)

def group205 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF", "1RB0LF_1RC---_0RD1LC_1LE0RE_1LF1RA_1RA0LA", "1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE", "1RB1LC_1LC0RC_1LD0RB_1LE---_0LF1RE_1RA0LA"]
    ["1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE"]
    [
      ⟨"1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF", "1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE", edge_g205_f2_t0_WeightedTransfer⟩,
      ⟨"1RB0LF_1RC---_0RD1LC_1LE0RE_1LF1RA_1RA0LA", "1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE", group205OneWeightedTransfer⟩,
      ⟨"1RB1LC_1LC0RC_1LD0RB_1LE---_0LF1RE_1RA0LA", "1RB---_0RC1LB_1LD0RD_1LE1RF_1RF0LF_1RA0LE", group205ThreeWeightedTransfer⟩
    ] (by decide)

def group206 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA", "1RB0LF_1RC0LB_1LD---_0RE1LE_1RF1LA_1RA0RD"]
    ["1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA"]
    [
      ⟨"1RB0LF_1RC0LB_1LD---_0RE1LE_1RF1LA_1RA0RD", "1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA", edge_g206_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group207 : GroupReduction weightedP := identity weightedP ["1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---"]

def group209 : GroupReduction weightedP := identity weightedP ["1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---"]

def group210 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---"]

def group211 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---", "1RB---_1RC0LF_1RD1RB_1RE0RA_1RF0RB_1LB1LE"]
    ["1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---"]
    [
      ⟨"1RB---_1RC0LF_1RD1RB_1RE0RA_1RF0RB_1LB1LE", "1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---", edge_g211_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group212 : GroupReduction weightedP := identity weightedP ["1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA"]

def group213 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---"]

def group214 : GroupReduction weightedP := identity weightedP ["1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF", "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0RC"]

def group215 : GroupReduction weightedP := identity weightedP ["1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA"]

def group216 : GroupReduction weightedP := identity weightedP ["1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---"]

def group217 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB", "1RB0LB_1LC0RE_---1LD_1LE0LA_1RB1RF_0LB0LC"]
    ["1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB"]
    [
      ⟨"1RB0LB_1LC0RE_---1LD_1LE0LA_1RB1RF_0LB0LC", "1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB", edge_g217_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group218 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---", "1RB0RA_1LC0LB_1RE0LD_1LE0LF_1LA0RC_1LA---"]
    ["1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---"]
    [
      ⟨"1RB0RA_1LC0LB_1RE0LD_1LE0LF_1LA0RC_1LA---", "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---", edge_g218_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group219 : GroupReduction weightedP := identity weightedP ["1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---"]

def group220 : GroupReduction weightedP := identity weightedP ["1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD"]

def group221 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---"]

def group222 : GroupReduction weightedP := identity weightedP ["1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE", "1RB1RD_0LC0LA_1RA1LC_1RA1LE_1RF0LD_---0RE", "1RB1RD_0LC1RA_1RA1LC_1RA1LE_1RF0LD_---0RE"]

def group223 : GroupReduction weightedP := identity weightedP ["1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---"]

def group224 : GroupReduction weightedP := identity weightedP ["1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---"]

def group225 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---"]

def group226 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD", "1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---", "1RB---_1LB0LC_0LD0RA_0LE1RA_0RF0LC_1RE1RC"]
    ["1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---", "1RB---_1LB0LC_0LD0RA_0LE1RA_0RF0LC_1RE1RC"]
    [
      ⟨"1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD", "1RB0RD_0LC0RD_1LB1LD_0RE0LF_0RB1LF_1LA---", edge_g226_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group227 : GroupReduction weightedP := identity weightedP ["1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---"]

def group228 : GroupReduction weightedP := identity weightedP ["1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF"]

def group229 : GroupReduction weightedP := identity weightedP ["1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB"]

def group230 : GroupReduction weightedP := identity weightedP ["1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---"]

def group231 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---", "1RB1RF_1LC0LE_1RD0LB_0RA1RC_0RC0LA_0RC---"]
    ["1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---"]
    [
      ⟨"1RB1RF_1LC0LE_1RD0LB_0RA1RC_0RC0LA_0RC---", "1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---", edge_g231_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group232 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF", "1RB1RA_0RC0LD_1LD0RF_0LE0LC_1LB1LD_1RA---"]
    ["1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF"]
    [
      ⟨"1RB1RA_0RC0LD_1LD0RF_0LE0LC_1LB1LD_1RA---", "1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF", edge_g232_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group233 : GroupReduction weightedP := identity weightedP ["1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---", "1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LE---", "1RB0LC_0RC0RB_1LD0RF_0RD1LE_0LF---_1LA0LB", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RC---"]

def group234 : GroupReduction weightedP := identity weightedP ["1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF"]

def group235 : GroupReduction weightedP := identity weightedP ["1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA"]

def group236 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC", "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB", "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0LA_---0RB", "1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0RD_---0RB", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1LD0RB_---0LC", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC"]
    ["1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC", "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC"]
    [
      ⟨"1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0RD_---0RB", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC", edge_g236_f3_t0_WeightedTransfer⟩,
      ⟨"1RB0RF_1LC1RD_1LA1LC_1RA1RE_1LD0RB_---0LC", "1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB", edge_g236_f4_t1_WeightedTransfer⟩,
      ⟨"1RB1LD_1RC1RB_1LA0LF_1LC1LE_0LA0LA_---0RB", "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC", edge_g236_f5_t2_WeightedTransfer⟩
    ] (by decide)

def group237 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---", "1RB1RE_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---"]
    ["1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---"]
    [
      ⟨"1RB1RE_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---", "1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---", edge_g237_f1_t0_WeightedTransfer⟩
    ] (by decide)

def group238 : GroupReduction weightedP :=
  byEdgesChecked weightedP
    ["1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC", "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC", "1RB0LC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD", "1RB1RC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD"]
    ["1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC", "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC"]
    [
      ⟨"1RB1RC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD", "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC", edge_g238_f3_t0_WeightedTransfer⟩,
      ⟨"1RB0LC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD", "1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB0LC", edge_g238_f2_t1_WeightedTransfer⟩
    ] (by decide)

def group239 : GroupReduction weightedP := identity weightedP ["1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA"]

def group240 : GroupReduction weightedP := identity weightedP ["1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---"]

def group241 : GroupReduction weightedP := identity weightedP ["1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---"]

def group242 : GroupReduction weightedP := identity weightedP ["1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF"]

def group243 : GroupReduction weightedP := identity weightedP ["1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD", "1RB0RA_1LC0RD_---1RD_1LF1LE_1RE0LD_1RA1LB", "1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RF0LD", "1RB0RA_1LC0RD_---0LD_1LE0LF_1RA1LB_0LF1RB"]

def group244 : GroupReduction weightedP := identity weightedP ["1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---"]

def part05 : List (GroupReduction weightedP) := [group196, group197, group198, group199, group200, group201, group202, group203, group204, group205, group206, group207, group209, group210, group211, group212, group213, group214, group215, group216, group217, group218, group219, group220, group221, group222, group223, group224, group225, group226, group227, group228, group229, group230, group231, group232, group233, group234, group235, group236, group237, group238, group239, group240, group241, group242, group243, group244]
theorem part05_original_count : (original weightedP part05).length = 94 := by decide
theorem part05_selected_count : (selected weightedP part05).length = 70 := by decide

end BB6.RosterPrimitive
