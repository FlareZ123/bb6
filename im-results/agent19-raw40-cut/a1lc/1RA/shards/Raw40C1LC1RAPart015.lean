import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p16_07 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,true,1⟩)
abbrev p16_07_00 := refine p16_07 (4,false) (some ⟨false,false,0⟩)
def t16_07_00 : PartialAudit := .closed (.cycle 15 25 false (1))
theorem c16_07_00 : canonicalCheck 89 p16_07_00 5 t16_07_00 = true := by decide +kernel
theorem nr16_07_00 : canonicalResiduals p16_07_00 5 t16_07_00 = [] := by decide +kernel
abbrev p16_07_01 := refine p16_07 (4,false) (some ⟨false,false,1⟩)
def t16_07_01 : PartialAudit := .closed (.cycle 21 10 true (-2))
theorem c16_07_01 : canonicalCheck 89 p16_07_01 5 t16_07_01 = true := by decide +kernel
theorem nr16_07_01 : canonicalResiduals p16_07_01 5 t16_07_01 = [] := by decide +kernel
abbrev p16_07_02 := refine p16_07 (4,false) (some ⟨false,false,2⟩)
def t16_07_02 : PartialAudit := .closed (.cycle 19 1 false (-1))
theorem c16_07_02 : canonicalCheck 89 p16_07_02 5 t16_07_02 = true := by decide +kernel
theorem nr16_07_02 : canonicalResiduals p16_07_02 5 t16_07_02 = [] := by decide +kernel
abbrev p16_07_03 := refine p16_07 (4,false) (some ⟨false,false,3⟩)
def t16_07_03 : PartialAudit := .closed (.cycle 18 1 false (-2))
theorem c16_07_03 : canonicalCheck 89 p16_07_03 5 t16_07_03 = true := by decide +kernel
theorem nr16_07_03 : canonicalResiduals p16_07_03 5 t16_07_03 = [] := by decide +kernel
abbrev p16_07_04 := refine p16_07 (4,false) (some ⟨false,false,4⟩)
def t16_07_04 : PartialAudit := .closed (.cycle 17 1 false (-1))
theorem c16_07_04 : canonicalCheck 89 p16_07_04 5 t16_07_04 = true := by decide +kernel
theorem nr16_07_04 : canonicalResiduals p16_07_04 5 t16_07_04 = [] := by decide +kernel
abbrev p16_07_05 := refine p16_07 (4,false) (some ⟨false,false,5⟩)
def t16_07_05 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.last 32 (5,true),
.cycle 8 15 false (1),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.cycle 17 2 false (-1),
.cycle 18 1 false (-2),
.cycle 9 10 true (-2),
.cycle 12 8 true (-2),
.cycle 7 12 true (-2),
.cycle 19 1 false (-1),
.cycle 17 2 true (-2),
.last 20 (5,true),
.last 30 (5,true),
.last 32 (5,true),
.last 32 (5,true),
.cycle 19 1 false (-3),
.cycle 17 2 false (-1),
.cycle 18 1 false (-2),
.last 28 (5,true),
.last 26 (5,true),
.last 30 (5,true),
.cycle 8 12 false (1),
.last 20 (5,true),
.last 20 (5,true)]))
theorem c16_07_05 : canonicalCheck 89 p16_07_05 6 t16_07_05 = true := by decide +kernel
theorem nr16_07_05 : canonicalResiduals p16_07_05 6 t16_07_05 = [] := by decide +kernel
abbrev p16_07_06 := refine p16_07 (4,false) (some ⟨false,true,0⟩)
def t16_07_06 : PartialAudit := .closed (.cycle 6 12 true (-1))
theorem c16_07_06 : canonicalCheck 89 p16_07_06 5 t16_07_06 = true := by decide +kernel
theorem nr16_07_06 : canonicalResiduals p16_07_06 5 t16_07_06 = [] := by decide +kernel
abbrev p16_07_07 := refine p16_07 (4,false) (some ⟨false,true,1⟩)
def t16_07_07 : PartialAudit := .closed (.cycle 14 4 true (-1))
theorem c16_07_07 : canonicalCheck 89 p16_07_07 5 t16_07_07 = true := by decide +kernel
theorem nr16_07_07 : canonicalResiduals p16_07_07 5 t16_07_07 = [] := by decide +kernel
abbrev p16_07_08 := refine p16_07 (4,false) (some ⟨false,true,2⟩)
def t16_07_08 : PartialAudit := .closed (.cycle 16 2 true (-1))
theorem c16_07_08 : canonicalCheck 89 p16_07_08 5 t16_07_08 = true := by decide +kernel
theorem nr16_07_08 : canonicalResiduals p16_07_08 5 t16_07_08 = [] := by decide +kernel
abbrev p16_07_09 := refine p16_07 (4,false) (some ⟨false,true,3⟩)
def t16_07_09 : PartialAudit := .closed (.cycle 8 10 true (-1))
theorem c16_07_09 : canonicalCheck 89 p16_07_09 5 t16_07_09 = true := by decide +kernel
theorem nr16_07_09 : canonicalResiduals p16_07_09 5 t16_07_09 = [] := by decide +kernel
abbrev p16_07_10 := refine p16_07 (4,false) (some ⟨false,true,4⟩)
def t16_07_10 : PartialAudit := .closed (.cycle 13 26 true (-1))
theorem c16_07_10 : canonicalCheck 89 p16_07_10 5 t16_07_10 = true := by decide +kernel
theorem nr16_07_10 : canonicalResiduals p16_07_10 5 t16_07_10 = [] := by decide +kernel
abbrev p16_07_11 := refine p16_07 (4,false) (some ⟨false,true,5⟩)
def t16_07_11 : PartialAudit := .closed (.split 18 (5,true) (byMove [
.cycle 12 42 true (-1),
.cycle 7 58 true (-1),
.cycle 20 1 false (0),
.cycle 19 1 false (-1),
.last 20 (5,false),
.last 19 (5,false),
.cycle 6 58 true (-1),
.cycle 14 26 true (-1),
.cycle 29 1 false (5),
.cycle 8 50 true (-1),
.cycle 35 18 true (3),
.last 22 (5,false),
.cycle 9 10 true (-1),
.cycle 12 8 true (-1),
.cycle 7 12 true (-1),
.cycle 19 1 false (-1),
.cycle 17 2 true (-1),
.last 19 (5,false),
.cycle 15 4 true (-1),
.cycle 10 42 true (-1),
.cycle 12 34 true (-1),
.cycle 5 14 true (-1),
.cycle 35 18 true (3),
.last 22 (5,false)]))
theorem c16_07_11 : canonicalCheck 89 p16_07_11 6 t16_07_11 = true := by decide +kernel
theorem nr16_07_11 : canonicalResiduals p16_07_11 6 t16_07_11 = [] := by decide +kernel
abbrev p16_07_12 := refine p16_07 (4,false) (some ⟨true,false,0⟩)
def t16_07_12 : PartialAudit := .closed (.cycle 9 9 false (1))
theorem c16_07_12 : canonicalCheck 89 p16_07_12 5 t16_07_12 = true := by decide +kernel
theorem nr16_07_12 : canonicalResiduals p16_07_12 5 t16_07_12 = [] := by decide +kernel
abbrev p16_07_13 := refine p16_07 (4,false) (some ⟨true,false,1⟩)
def t16_07_13 : PartialAudit := .closed (.cycle 12 7 false (1))
theorem c16_07_13 : canonicalCheck 89 p16_07_13 5 t16_07_13 = true := by decide +kernel
theorem nr16_07_13 : canonicalResiduals p16_07_13 5 t16_07_13 = [] := by decide +kernel
abbrev p16_07_14 := refine p16_07 (4,false) (some ⟨true,false,2⟩)
def t16_07_14 : PartialAudit := .closed (.cycle 7 11 false (1))
theorem c16_07_14 : canonicalCheck 89 p16_07_14 5 t16_07_14 = true := by decide +kernel
theorem nr16_07_14 : canonicalResiduals p16_07_14 5 t16_07_14 = [] := by decide +kernel
abbrev p16_07_15 := refine p16_07 (4,false) (some ⟨true,false,3⟩)
def t16_07_15 : PartialAudit := .closed (.cycle 18 1 false (-2))
theorem c16_07_15 : canonicalCheck 89 p16_07_15 5 t16_07_15 = true := by decide +kernel
theorem nr16_07_15 : canonicalResiduals p16_07_15 5 t16_07_15 = [] := by decide +kernel
abbrev p16_07_16 := refine p16_07 (4,false) (some ⟨true,false,4⟩)
def t16_07_16 : PartialAudit := .closed (.cycle 17 1 false (-1))
theorem c16_07_16 : canonicalCheck 89 p16_07_16 5 t16_07_16 = true := by decide +kernel
theorem nr16_07_16 : canonicalResiduals p16_07_16 5 t16_07_16 = [] := by decide +kernel
abbrev p16_07_17 := refine p16_07 (4,false) (some ⟨true,false,5⟩)
def t16_07_17 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.last 27 (5,true),
.last 31 (5,true),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.cycle 17 2 false (-1),
.cycle 18 1 false (-2),
.cycle 6 13 false (1),
.cycle 14 5 false (1),
.cycle 16 3 false (0),
.cycle 8 11 false (1),
.cycle 13 6 true (-2),
.last 19 (5,true),
.cycle 9 10 false (1),
.cycle 12 8 false (1),
.cycle 7 12 false (1),
.cycle 19 1 false (-3),
.cycle 17 2 false (-1),
.cycle 18 1 false (-2),
.cycle 15 4 false (1),
.cycle 10 9 false (1),
.cycle 12 7 false (1),
.cycle 5 14 false (1),
.last 24 (5,true),
.last 19 (5,true)]))
theorem c16_07_17 : canonicalCheck 89 p16_07_17 6 t16_07_17 = true := by decide +kernel
theorem nr16_07_17 : canonicalResiduals p16_07_17 6 t16_07_17 = [] := by decide +kernel
abbrev p16_07_18 := refine p16_07 (4,false) (some ⟨true,true,0⟩)
def t16_07_18 : PartialAudit := .closed (.cycle 15 3 false (1))
theorem c16_07_18 : canonicalCheck 89 p16_07_18 5 t16_07_18 = true := by decide +kernel
theorem nr16_07_18 : canonicalResiduals p16_07_18 5 t16_07_18 = [] := by decide +kernel
abbrev p16_07_19 := refine p16_07 (4,false) (some ⟨true,true,1⟩)
def t16_07_19 : PartialAudit := .closed (.cycle 10 8 true (-1))
theorem c16_07_19 : canonicalCheck 89 p16_07_19 5 t16_07_19 = true := by decide +kernel
theorem nr16_07_19 : canonicalResiduals p16_07_19 5 t16_07_19 = [] := by decide +kernel
abbrev p16_07_20 := refine p16_07 (4,false) (some ⟨true,true,2⟩)
def t16_07_20 : PartialAudit := .closed (.cycle 12 6 true (-1))
theorem c16_07_20 : canonicalCheck 89 p16_07_20 5 t16_07_20 = true := by decide +kernel
theorem nr16_07_20 : canonicalResiduals p16_07_20 5 t16_07_20 = [] := by decide +kernel
abbrev p16_07_21 := refine p16_07 (4,false) (some ⟨true,true,3⟩)
def t16_07_21 : PartialAudit := .closed (.cycle 5 13 false (1))
theorem c16_07_21 : canonicalCheck 89 p16_07_21 5 t16_07_21 = true := by decide +kernel
theorem nr16_07_21 : canonicalResiduals p16_07_21 5 t16_07_21 = [] := by decide +kernel
abbrev p16_07_22 := refine p16_07 (4,false) (some ⟨true,true,4⟩)
def t16_07_22 : PartialAudit := .closed (.cycle 13 26 true (-1))
theorem c16_07_22 : canonicalCheck 89 p16_07_22 5 t16_07_22 = true := by decide +kernel
theorem nr16_07_22 : canonicalResiduals p16_07_22 5 t16_07_22 = [] := by decide +kernel
abbrev p16_07_23 := refine p16_07 (4,false) (some ⟨true,true,5⟩)
def t16_07_23 : PartialAudit := .closed (.split 18 (5,true) (byMove [
.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 32, 64, 64],[15, 1, 15, 15, 2, 15, 64],112⟩,
.cycle 9 50 true (-1),
.cycle 16 3 false (0),
.cycle 15 18 false (2),
.cycle 12 42 true (-1),
.last 20 (5,false),
.cycle 6 58 true (-1),
.cycle 14 26 true (-1),
.cycle 16 28 true (-1),
.cycle 8 50 true (-1),
.cycle 35 18 true (3),
.last 22 (5,false),
.cycle 6 13 false (1),
.cycle 14 5 false (1),
.cycle 16 3 false (0),
.cycle 8 11 false (1),
.cycle 13 6 true (-1),
.last 20 (5,false),
.cycle 11 8 true (-1),
.cycle 10 42 true (-1),
.cycle 12 34 true (-1),
.cycle 15 5 false (1),
.cycle 35 18 true (3),
.last 22 (5,false)]))
theorem c16_07_23 : canonicalCheck 89 p16_07_23 6 t16_07_23 = true := by decide +kernel
theorem nr16_07_23 : canonicalResiduals p16_07_23 6 t16_07_23 = [] := by decide +kernel
def k16_07 : Move → PartialAudit := byPartialMove [t16_07_00,t16_07_01,t16_07_02,t16_07_03,t16_07_04,t16_07_05,t16_07_06,t16_07_07,t16_07_08,t16_07_09,t16_07_10,t16_07_11,t16_07_12,t16_07_13,t16_07_14,t16_07_15,t16_07_16,t16_07_17,t16_07_18,t16_07_19,t16_07_20,t16_07_21,t16_07_22,t16_07_23]
def t16_07 : PartialAudit := .split 17 (4,false) k16_07
theorem q16_07 : zipQueryOK 89 p16_07 17 (4,false) = true := by decide
theorem ck16_07 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_07 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_07 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_07_00
  · exact c16_07_06
  · exact c16_07_12
  · exact c16_07_18
  · exact c16_07_01
  · exact c16_07_07
  · exact c16_07_13
  · exact c16_07_19
  · exact c16_07_02
  · exact c16_07_08
  · exact c16_07_14
  · exact c16_07_20
  · exact c16_07_03
  · exact c16_07_09
  · exact c16_07_15
  · exact c16_07_21
  · exact c16_07_04
  · exact c16_07_10
  · exact c16_07_16
  · exact c16_07_22
  · exact c16_07_05
  · exact c16_07_11
  · exact c16_07_17
  · exact c16_07_23
theorem c16_07 : canonicalCheck 89 p16_07 5 t16_07 = true := by
  simp only [t16_07,canonicalCheck,q16_07,Bool.true_and]
  exact allMoves_of _ ck16_07
theorem nr16_07 : canonicalResiduals p16_07 5 t16_07 = [] := by
  unfold t16_07
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_07_00
  · exact nr16_07_06
  · exact nr16_07_12
  · exact nr16_07_18
  · exact nr16_07_01
  · exact nr16_07_07
  · exact nr16_07_13
  · exact nr16_07_19
  · exact nr16_07_02
  · exact nr16_07_08
  · exact nr16_07_14
  · exact nr16_07_20
  · exact nr16_07_03
  · exact nr16_07_09
  · exact nr16_07_15
  · exact nr16_07_21
  · exact nr16_07_04
  · exact nr16_07_10
  · exact nr16_07_16
  · exact nr16_07_22
  · exact nr16_07_05
  · exact nr16_07_11
  · exact nr16_07_17
  · exact nr16_07_23
abbrev p16_08 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,true,2⟩)
abbrev p16_08_00 := refine p16_08 (4,false) (some ⟨false,false,0⟩)
def t16_08_00 : PartialAudit := .closed (.cycle 14 21 false (1))
theorem c16_08_00 : canonicalCheck 89 p16_08_00 5 t16_08_00 = true := by decide +kernel
theorem nr16_08_00 : canonicalResiduals p16_08_00 5 t16_08_00 = [] := by decide +kernel
abbrev p16_08_01 := refine p16_08 (4,false) (some ⟨false,false,1⟩)
def t16_08_01 : PartialAudit := .closed (.cycle 19 8 true (-2))
theorem c16_08_01 : canonicalCheck 89 p16_08_01 5 t16_08_01 = true := by decide +kernel
theorem nr16_08_01 : canonicalResiduals p16_08_01 5 t16_08_01 = [] := by decide +kernel
abbrev p16_08_02 := refine p16_08 (4,false) (some ⟨false,false,2⟩)
def t16_08_02 : PartialAudit := .closed (.cycle 17 1 false (-1))
theorem c16_08_02 : canonicalCheck 89 p16_08_02 5 t16_08_02 = true := by decide +kernel
theorem nr16_08_02 : canonicalResiduals p16_08_02 5 t16_08_02 = [] := by decide +kernel
abbrev p16_08_03 := refine p16_08 (4,false) (some ⟨false,false,3⟩)
def t16_08_03 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_08_03 : canonicalCheck 89 p16_08_03 5 t16_08_03 = true := by decide +kernel
theorem nr16_08_03 : canonicalResiduals p16_08_03 5 t16_08_03 = [] := by decide +kernel
abbrev p16_08_04 := refine p16_08 (4,false) (some ⟨false,false,4⟩)
def t16_08_04 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c16_08_04 : canonicalCheck 89 p16_08_04 5 t16_08_04 = true := by decide +kernel
theorem nr16_08_04 : canonicalResiduals p16_08_04 5 t16_08_04 = [] := by decide +kernel
abbrev p16_08_05 := refine p16_08 (4,false) (some ⟨false,false,5⟩)
def t16_08_05 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 28 (5,true),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 15 2 false (-1),
.cycle 16 1 false (-2),
.cycle 9 8 true (-2),
.cycle 12 6 true (-2),
.cycle 7 10 true (-2),
.cycle 17 1 false (-1),
.cycle 15 2 true (-2),
.last 18 (5,true),
.last 26 (5,true),
.cycle 12 6 false (0),
.last 28 (5,true),
.cycle 17 1 false (-3),
.cycle 15 2 false (-1),
.cycle 16 1 false (-2),
.last 24 (5,true),
.last 22 (5,true),
.last 26 (5,true),
.cycle 8 10 false (1),
.last 18 (5,true),
.last 18 (5,true)]))
theorem c16_08_05 : canonicalCheck 89 p16_08_05 6 t16_08_05 = true := by decide +kernel
theorem nr16_08_05 : canonicalResiduals p16_08_05 6 t16_08_05 = [] := by decide +kernel
abbrev p16_08_06 := refine p16_08 (4,false) (some ⟨false,true,0⟩)
def t16_08_06 : PartialAudit := .closed (.cycle 6 10 true (-1))
theorem c16_08_06 : canonicalCheck 89 p16_08_06 5 t16_08_06 = true := by decide +kernel
theorem nr16_08_06 : canonicalResiduals p16_08_06 5 t16_08_06 = [] := by decide +kernel
abbrev p16_08_07 := refine p16_08 (4,false) (some ⟨false,true,1⟩)
def t16_08_07 : PartialAudit := .closed (.cycle 14 4 true (-1))
theorem c16_08_07 : canonicalCheck 89 p16_08_07 5 t16_08_07 = true := by decide +kernel
theorem nr16_08_07 : canonicalResiduals p16_08_07 5 t16_08_07 = [] := by decide +kernel
abbrev p16_08_08 := refine p16_08 (4,false) (some ⟨false,true,2⟩)
def t16_08_08 : PartialAudit := .closed (.cycle 14 2 true (-1))
theorem c16_08_08 : canonicalCheck 89 p16_08_08 5 t16_08_08 = true := by decide +kernel
theorem nr16_08_08 : canonicalResiduals p16_08_08 5 t16_08_08 = [] := by decide +kernel
abbrev p16_08_09 := refine p16_08 (4,false) (some ⟨false,true,3⟩)
def t16_08_09 : PartialAudit := .closed (.cycle 8 8 true (-1))
theorem c16_08_09 : canonicalCheck 89 p16_08_09 5 t16_08_09 = true := by decide +kernel
theorem nr16_08_09 : canonicalResiduals p16_08_09 5 t16_08_09 = [] := by decide +kernel
abbrev p16_08_10 := refine p16_08 (4,false) (some ⟨false,true,4⟩)
def t16_08_10 : PartialAudit := .closed (.cycle 27 1 false (5))
theorem c16_08_10 : canonicalCheck 89 p16_08_10 5 t16_08_10 = true := by decide +kernel
theorem nr16_08_10 : canonicalResiduals p16_08_10 5 t16_08_10 = [] := by decide +kernel
abbrev p16_08_11 := refine p16_08 (4,false) (some ⟨false,true,5⟩)
def t16_08_11 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.cycle 12 40 true (-1),
.cycle 7 50 true (-1),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.last 18 (5,false),
.last 17 (5,false),
.cycle 6 50 true (-1),
.cycle 14 26 true (-1),
.cycle 27 1 false (5),
.cycle 8 42 true (-1),
.cycle 23 1 false (5),
.last 20 (5,false),
.cycle 9 8 true (-1),
.cycle 12 6 true (-1),
.cycle 7 10 true (-1),
.cycle 17 1 false (-1),
.cycle 15 2 true (-1),
.last 17 (5,false),
.cycle 14 4 true (-1),
.cycle 10 34 true (-1),
.cycle 17 22 true (0),
.cycle 5 12 true (-1),
.cycle 8 18 true (-1),
.last 20 (5,false)]))
theorem c16_08_11 : canonicalCheck 89 p16_08_11 6 t16_08_11 = true := by decide +kernel
theorem nr16_08_11 : canonicalResiduals p16_08_11 6 t16_08_11 = [] := by decide +kernel
abbrev p16_08_12 := refine p16_08 (4,false) (some ⟨true,false,0⟩)
def t16_08_12 : PartialAudit := .closed (.cycle 9 7 false (1))
theorem c16_08_12 : canonicalCheck 89 p16_08_12 5 t16_08_12 = true := by decide +kernel
theorem nr16_08_12 : canonicalResiduals p16_08_12 5 t16_08_12 = [] := by decide +kernel
abbrev p16_08_13 := refine p16_08 (4,false) (some ⟨true,false,1⟩)
def t16_08_13 : PartialAudit := .closed (.cycle 12 5 false (0))
theorem c16_08_13 : canonicalCheck 89 p16_08_13 5 t16_08_13 = true := by decide +kernel
theorem nr16_08_13 : canonicalResiduals p16_08_13 5 t16_08_13 = [] := by decide +kernel
abbrev p16_08_14 := refine p16_08 (4,false) (some ⟨true,false,2⟩)
def t16_08_14 : PartialAudit := .closed (.cycle 7 9 false (1))
theorem c16_08_14 : canonicalCheck 89 p16_08_14 5 t16_08_14 = true := by decide +kernel
theorem nr16_08_14 : canonicalResiduals p16_08_14 5 t16_08_14 = [] := by decide +kernel
abbrev p16_08_15 := refine p16_08 (4,false) (some ⟨true,false,3⟩)
def t16_08_15 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_08_15 : canonicalCheck 89 p16_08_15 5 t16_08_15 = true := by decide +kernel
theorem nr16_08_15 : canonicalResiduals p16_08_15 5 t16_08_15 = [] := by decide +kernel
abbrev p16_08_16 := refine p16_08 (4,false) (some ⟨true,false,4⟩)
def t16_08_16 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c16_08_16 : canonicalCheck 89 p16_08_16 5 t16_08_16 = true := by decide +kernel
theorem nr16_08_16 : canonicalResiduals p16_08_16 5 t16_08_16 = [] := by decide +kernel
abbrev p16_08_17 := refine p16_08 (4,false) (some ⟨true,false,5⟩)
def t16_08_17 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 23 (5,true),
.last 27 (5,true),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 15 2 false (-1),
.cycle 16 1 false (-2),
.cycle 6 11 false (1),
.cycle 14 5 false (0),
.cycle 14 3 false (0),
.cycle 8 9 false (1),
.cycle 13 4 true (-2),
.last 17 (5,true),
.cycle 9 8 false (1),
.cycle 12 6 false (0),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.cycle 15 2 false (-1),
.cycle 16 1 false (-2),
.cycle 14 4 false (0),
.cycle 10 7 false (1),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.last 20 (5,true),
.last 17 (5,true)]))
theorem c16_08_17 : canonicalCheck 89 p16_08_17 6 t16_08_17 = true := by decide +kernel
theorem nr16_08_17 : canonicalResiduals p16_08_17 6 t16_08_17 = [] := by decide +kernel
abbrev p16_08_18 := refine p16_08 (4,false) (some ⟨true,true,0⟩)
def t16_08_18 : PartialAudit := .closed (.cycle 14 3 false (0))
theorem c16_08_18 : canonicalCheck 89 p16_08_18 5 t16_08_18 = true := by decide +kernel
theorem nr16_08_18 : canonicalResiduals p16_08_18 5 t16_08_18 = [] := by decide +kernel
abbrev p16_08_19 := refine p16_08 (4,false) (some ⟨true,true,1⟩)
def t16_08_19 : PartialAudit := .closed (.cycle 10 6 true (-1))
theorem c16_08_19 : canonicalCheck 89 p16_08_19 5 t16_08_19 = true := by decide +kernel
theorem nr16_08_19 : canonicalResiduals p16_08_19 5 t16_08_19 = [] := by decide +kernel
abbrev p16_08_20 := refine p16_08 (4,false) (some ⟨true,true,2⟩)
def t16_08_20 : PartialAudit := .closed (.cycle 12 4 true (-1))
theorem c16_08_20 : canonicalCheck 89 p16_08_20 5 t16_08_20 = true := by decide +kernel
theorem nr16_08_20 : canonicalResiduals p16_08_20 5 t16_08_20 = [] := by decide +kernel
abbrev p16_08_21 := refine p16_08 (4,false) (some ⟨true,true,3⟩)
def t16_08_21 : PartialAudit := .closed (.cycle 5 11 false (1))
theorem c16_08_21 : canonicalCheck 89 p16_08_21 5 t16_08_21 = true := by decide +kernel
theorem nr16_08_21 : canonicalResiduals p16_08_21 5 t16_08_21 = [] := by decide +kernel
abbrev p16_08_22 := refine p16_08 (4,false) (some ⟨true,true,4⟩)
def t16_08_22 : PartialAudit := .closed (.cycle 13 26 true (-1))
theorem c16_08_22 : canonicalCheck 89 p16_08_22 5 t16_08_22 = true := by decide +kernel
theorem nr16_08_22 : canonicalResiduals p16_08_22 5 t16_08_22 = [] := by decide +kernel
abbrev p16_08_23 := refine p16_08 (4,false) (some ⟨true,true,5⟩)
def t16_08_23 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 32, 64, 64],[15, 1, 15, 15, 4, 15, 64],112⟩,
.cycle 9 42 true (-1),
.cycle 14 3 false (0),
.cycle 14 16 false (2),
.cycle 7 50 true (-1),
.last 18 (5,false),
.cycle 6 50 true (-1),
.cycle 14 26 true (-1),
.cycle 14 26 true (-1),
.cycle 8 42 true (-1),
.last 45 (5,false),
.last 20 (5,false),
.cycle 6 11 false (1),
.cycle 14 5 false (0),
.cycle 14 3 false (0),
.cycle 8 9 false (1),
.cycle 13 4 true (-1),
.last 18 (5,false),
.cycle 11 6 true (-1),
.cycle 10 34 true (-1),
.cycle 12 30 true (-1),
.cycle 14 5 false (1),
.cycle 13 20 true (-1),
.last 20 (5,false)]))
theorem c16_08_23 : canonicalCheck 89 p16_08_23 6 t16_08_23 = true := by decide +kernel
theorem nr16_08_23 : canonicalResiduals p16_08_23 6 t16_08_23 = [] := by decide +kernel
def k16_08 : Move → PartialAudit := byPartialMove [t16_08_00,t16_08_01,t16_08_02,t16_08_03,t16_08_04,t16_08_05,t16_08_06,t16_08_07,t16_08_08,t16_08_09,t16_08_10,t16_08_11,t16_08_12,t16_08_13,t16_08_14,t16_08_15,t16_08_16,t16_08_17,t16_08_18,t16_08_19,t16_08_20,t16_08_21,t16_08_22,t16_08_23]
def t16_08 : PartialAudit := .split 15 (4,false) k16_08
theorem q16_08 : zipQueryOK 89 p16_08 15 (4,false) = true := by decide
theorem ck16_08 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_08 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_08 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_08_00
  · exact c16_08_06
  · exact c16_08_12
  · exact c16_08_18
  · exact c16_08_01
  · exact c16_08_07
  · exact c16_08_13
  · exact c16_08_19
  · exact c16_08_02
  · exact c16_08_08
  · exact c16_08_14
  · exact c16_08_20
  · exact c16_08_03
  · exact c16_08_09
  · exact c16_08_15
  · exact c16_08_21
  · exact c16_08_04
  · exact c16_08_10
  · exact c16_08_16
  · exact c16_08_22
  · exact c16_08_05
  · exact c16_08_11
  · exact c16_08_17
  · exact c16_08_23
theorem c16_08 : canonicalCheck 89 p16_08 5 t16_08 = true := by
  simp only [t16_08,canonicalCheck,q16_08,Bool.true_and]
  exact allMoves_of _ ck16_08
theorem nr16_08 : canonicalResiduals p16_08 5 t16_08 = [] := by
  unfold t16_08
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_08_00
  · exact nr16_08_06
  · exact nr16_08_12
  · exact nr16_08_18
  · exact nr16_08_01
  · exact nr16_08_07
  · exact nr16_08_13
  · exact nr16_08_19
  · exact nr16_08_02
  · exact nr16_08_08
  · exact nr16_08_14
  · exact nr16_08_20
  · exact nr16_08_03
  · exact nr16_08_09
  · exact nr16_08_15
  · exact nr16_08_21
  · exact nr16_08_04
  · exact nr16_08_10
  · exact nr16_08_16
  · exact nr16_08_22
  · exact nr16_08_05
  · exact nr16_08_11
  · exact nr16_08_17
  · exact nr16_08_23
abbrev p16_09 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,true,3⟩)
def t16_09 : PartialAudit := .closed (.cycle 8 6 true (-1))
theorem c16_09 : canonicalCheck 89 p16_09 5 t16_09 = true := by decide +kernel
theorem nr16_09 : canonicalResiduals p16_09 5 t16_09 = [] := by decide +kernel
abbrev p16_10 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,true,4⟩)
abbrev p16_10_00 := refine p16_10 (4,false) (some ⟨false,false,0⟩)
def t16_10_00 : PartialAudit := .closed (.cycle 0 19 true (-1))
theorem c16_10_00 : canonicalCheck 89 p16_10_00 5 t16_10_00 = true := by decide +kernel
theorem nr16_10_00 : canonicalResiduals p16_10_00 5 t16_10_00 = [] := by decide +kernel
abbrev p16_10_01 := refine p16_10 (4,false) (some ⟨false,false,1⟩)
def t16_10_01 : PartialAudit := .closed (.cycle 14 14 true (0))
theorem c16_10_01 : canonicalCheck 89 p16_10_01 5 t16_10_01 = true := by decide +kernel
theorem nr16_10_01 : canonicalResiduals p16_10_01 5 t16_10_01 = [] := by decide +kernel
abbrev p16_10_02 := refine p16_10 (4,false) (some ⟨false,false,2⟩)
def t16_10_02 : PartialAudit := .closed (.cycle 20 1 false (4))
theorem c16_10_02 : canonicalCheck 89 p16_10_02 5 t16_10_02 = true := by decide +kernel
theorem nr16_10_02 : canonicalResiduals p16_10_02 5 t16_10_02 = [] := by decide +kernel
abbrev p16_10_03 := refine p16_10 (4,false) (some ⟨false,false,3⟩)
def t16_10_03 : PartialAudit := .closed (.cycle 19 1 false (3))
theorem c16_10_03 : canonicalCheck 89 p16_10_03 5 t16_10_03 = true := by decide +kernel
theorem nr16_10_03 : canonicalResiduals p16_10_03 5 t16_10_03 = [] := by decide +kernel
abbrev p16_10_04 := refine p16_10 (4,false) (some ⟨false,false,4⟩)
def t16_10_04 : PartialAudit := .closed (.cycle 18 1 false (4))
theorem c16_10_04 : canonicalCheck 89 p16_10_04 5 t16_10_04 = true := by decide +kernel
theorem nr16_10_04 : canonicalResiduals p16_10_04 5 t16_10_04 = [] := by decide +kernel
abbrev p16_10_05 := refine p16_10 (4,false) (some ⟨false,false,5⟩)
def t16_10_05 : PartialAudit := .closed (.split 19 (5,false) (byMove [
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 21 1 false (3),
.cycle 20 1 false (2),
.cycle 18 2 false (4),
.cycle 19 1 false (3),
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 21 1 false (5),
.cycle 20 1 false (4),
.cycle 18 2 true (3),
.cycle 19 1 true (3),
.cycle 13 18 true (-1),
.cycle 16 6 true (2),
.cycle 13 20 true (-1),
.cycle 20 1 false (2),
.cycle 18 2 false (4),
.cycle 19 1 false (3),
.cycle 13 22 true (-1),
.cycle 1 19 true (-1),
.cycle 14 14 true (0),
.cycle 15 11 true (1),
.last 21 (5,true),
.cycle 19 1 true (3)]))
theorem c16_10_05 : canonicalCheck 89 p16_10_05 6 t16_10_05 = true := by decide +kernel
theorem nr16_10_05 : canonicalResiduals p16_10_05 6 t16_10_05 = [] := by decide +kernel
abbrev p16_10_06 := refine p16_10 (4,false) (some ⟨false,true,0⟩)
def t16_10_06 : PartialAudit := .closed (.cycle 0 19 true (-1))
theorem c16_10_06 : canonicalCheck 89 p16_10_06 5 t16_10_06 = true := by decide +kernel
theorem nr16_10_06 : canonicalResiduals p16_10_06 5 t16_10_06 = [] := by decide +kernel
abbrev p16_10_07 := refine p16_10 (4,false) (some ⟨false,true,1⟩)
def t16_10_07 : PartialAudit := .closed (.cycle 14 14 true (0))
theorem c16_10_07 : canonicalCheck 89 p16_10_07 5 t16_10_07 = true := by decide +kernel
theorem nr16_10_07 : canonicalResiduals p16_10_07 5 t16_10_07 = [] := by decide +kernel
abbrev p16_10_08 := refine p16_10 (4,false) (some ⟨false,true,2⟩)
def t16_10_08 : PartialAudit := .closed (.cycle 20 1 false (6))
theorem c16_10_08 : canonicalCheck 89 p16_10_08 5 t16_10_08 = true := by decide +kernel
theorem nr16_10_08 : canonicalResiduals p16_10_08 5 t16_10_08 = [] := by decide +kernel
abbrev p16_10_09 := refine p16_10 (4,false) (some ⟨false,true,3⟩)
def t16_10_09 : PartialAudit := .closed (.cycle 19 1 false (5))
theorem c16_10_09 : canonicalCheck 89 p16_10_09 5 t16_10_09 = true := by decide +kernel
theorem nr16_10_09 : canonicalResiduals p16_10_09 5 t16_10_09 = [] := by decide +kernel
abbrev p16_10_10 := refine p16_10 (4,false) (some ⟨false,true,4⟩)
def t16_10_10 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c16_10_10 : canonicalCheck 89 p16_10_10 5 t16_10_10 = true := by decide +kernel
theorem nr16_10_10 : canonicalResiduals p16_10_10 5 t16_10_10 = [] := by decide +kernel
abbrev p16_10_11 := refine p16_10 (4,false) (some ⟨false,true,5⟩)
def t16_10_11 : PartialAudit := .closed (.split 19 (5,false) (byMove [
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 21 1 false (5),
.cycle 20 1 false (4),
.cycle 18 2 true (4),
.cycle 19 1 false (5),
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 21 1 false (7),
.cycle 20 1 false (6),
.cycle 18 2 true (4),
.cycle 19 1 true (5),
.cycle 13 18 true (-1),
.cycle 16 6 true (2),
.cycle 13 20 true (-1),
.cycle 20 1 false (4),
.last 21 (5,true),
.cycle 19 1 false (5),
.last 29 (5,true),
.cycle 1 19 true (-1),
.cycle 14 14 true (0),
.cycle 15 11 true (1),
.cycle 18 2 true (4),
.cycle 19 1 true (5)]))
theorem c16_10_11 : canonicalCheck 89 p16_10_11 6 t16_10_11 = true := by decide +kernel
theorem nr16_10_11 : canonicalResiduals p16_10_11 6 t16_10_11 = [] := by decide +kernel
abbrev p16_10_12 := refine p16_10 (4,false) (some ⟨true,false,0⟩)
def t16_10_12 : PartialAudit := .closed (.cycle 13 17 true (-1))
theorem c16_10_12 : canonicalCheck 89 p16_10_12 5 t16_10_12 = true := by decide +kernel
theorem nr16_10_12 : canonicalResiduals p16_10_12 5 t16_10_12 = [] := by decide +kernel
abbrev p16_10_13 := refine p16_10 (4,false) (some ⟨true,false,1⟩)
def t16_10_13 : PartialAudit := .closed (.cycle 16 5 true (2))
theorem c16_10_13 : canonicalCheck 89 p16_10_13 5 t16_10_13 = true := by decide +kernel
theorem nr16_10_13 : canonicalResiduals p16_10_13 5 t16_10_13 = [] := by decide +kernel
abbrev p16_10_14 := refine p16_10 (4,false) (some ⟨true,false,2⟩)
def t16_10_14 : PartialAudit := .closed (.cycle 13 19 true (-1))
theorem c16_10_14 : canonicalCheck 89 p16_10_14 5 t16_10_14 = true := by decide +kernel
theorem nr16_10_14 : canonicalResiduals p16_10_14 5 t16_10_14 = [] := by decide +kernel
abbrev p16_10_15 := refine p16_10 (4,false) (some ⟨true,false,3⟩)
def t16_10_15 : PartialAudit := .closed (.cycle 19 1 false (3))
theorem c16_10_15 : canonicalCheck 89 p16_10_15 5 t16_10_15 = true := by decide +kernel
theorem nr16_10_15 : canonicalResiduals p16_10_15 5 t16_10_15 = [] := by decide +kernel
abbrev p16_10_16 := refine p16_10 (4,false) (some ⟨true,false,4⟩)
def t16_10_16 : PartialAudit := .closed (.cycle 18 1 false (4))
theorem c16_10_16 : canonicalCheck 89 p16_10_16 5 t16_10_16 = true := by decide +kernel
theorem nr16_10_16 : canonicalResiduals p16_10_16 5 t16_10_16 = [] := by decide +kernel
abbrev p16_10_17 := refine p16_10 (4,false) (some ⟨true,false,5⟩)
def t16_10_17 : PartialAudit := .closed (.split 19 (5,false) (byMove [
.cycle 16 7 true (2),
.cycle 13 21 true (-1),
.cycle 21 1 false (3),
.cycle 20 1 false (2),
.cycle 18 2 false (4),
.cycle 19 1 false (3),
.cycle 13 21 true (-1),
.cycle 27 5 false (5),
.cycle 18 3 false (4),
.cycle 13 19 true (-1),
.cycle 17 3 true (3),
.last 20 (5,true),
.cycle 15 9 true (1),
.cycle 15 7 true (1),
.cycle 15 11 true (1),
.cycle 20 1 false (2),
.cycle 18 2 false (4),
.cycle 19 1 false (3),
.cycle 18 4 false (4),
.cycle 13 17 true (-1),
.cycle 16 5 true (2),
.cycle 15 13 true (1),
.cycle 17 3 true (3),
.last 20 (5,true)]))
theorem c16_10_17 : canonicalCheck 89 p16_10_17 6 t16_10_17 = true := by decide +kernel
theorem nr16_10_17 : canonicalResiduals p16_10_17 6 t16_10_17 = [] := by decide +kernel
abbrev p16_10_18 := refine p16_10 (4,false) (some ⟨true,true,0⟩)
def t16_10_18 : PartialAudit := .closed (.cycle 25 3 false (5))
theorem c16_10_18 : canonicalCheck 89 p16_10_18 5 t16_10_18 = true := by decide +kernel
theorem nr16_10_18 : canonicalResiduals p16_10_18 5 t16_10_18 = [] := by decide +kernel
abbrev p16_10_19 := refine p16_10 (4,false) (some ⟨true,true,1⟩)
def t16_10_19 : PartialAudit := .closed (.cycle 1 18 true (-1))
theorem c16_10_19 : canonicalCheck 89 p16_10_19 5 t16_10_19 = true := by decide +kernel
theorem nr16_10_19 : canonicalResiduals p16_10_19 5 t16_10_19 = [] := by decide +kernel
abbrev p16_10_20 := refine p16_10 (4,false) (some ⟨true,true,2⟩)
def t16_10_20 : PartialAudit := .closed (.cycle 14 13 true (0))
theorem c16_10_20 : canonicalCheck 89 p16_10_20 5 t16_10_20 = true := by decide +kernel
theorem nr16_10_20 : canonicalResiduals p16_10_20 5 t16_10_20 = [] := by decide +kernel
abbrev p16_10_21 := refine p16_10 (4,false) (some ⟨true,true,3⟩)
def t16_10_21 : PartialAudit := .closed (.cycle 15 10 true (1))
theorem c16_10_21 : canonicalCheck 89 p16_10_21 5 t16_10_21 = true := by decide +kernel
theorem nr16_10_21 : canonicalResiduals p16_10_21 5 t16_10_21 = [] := by decide +kernel
abbrev p16_10_22 := refine p16_10 (4,false) (some ⟨true,true,4⟩)
def t16_10_22 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c16_10_22 : canonicalCheck 89 p16_10_22 5 t16_10_22 = true := by decide +kernel
theorem nr16_10_22 : canonicalResiduals p16_10_22 5 t16_10_22 = [] := by decide +kernel
abbrev p16_10_23 := refine p16_10 (4,false) (some ⟨true,true,5⟩)
def t16_10_23 : PartialAudit := .closed (.split 19 (5,false) (byMove [
.cycle 13 21 true (-1),
.last 30 (5,true),
.last 22 (5,true),
.cycle 13 19 true (-1),
.cycle 17 3 true (3),
.last 20 (5,true),
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 8 16 true (-1),
.cycle 14 13 true (0),
.cycle 18 2 true (4),
.cycle 19 1 true (5),
.cycle 15 12 true (1),
.last 24 (5,true),
.last 22 (5,true),
.cycle 15 10 true (1),
.cycle 16 4 true (2),
.last 20 (5,true),
.cycle 13 16 true (-1),
.last 28 (5,true),
.cycle 2 18 true (-1),
.cycle 14 15 true (0),
.cycle 18 2 true (4),
.cycle 19 1 true (5)]))
theorem c16_10_23 : canonicalCheck 89 p16_10_23 6 t16_10_23 = true := by decide +kernel
theorem nr16_10_23 : canonicalResiduals p16_10_23 6 t16_10_23 = [] := by decide +kernel
def k16_10 : Move → PartialAudit := byPartialMove [t16_10_00,t16_10_01,t16_10_02,t16_10_03,t16_10_04,t16_10_05,t16_10_06,t16_10_07,t16_10_08,t16_10_09,t16_10_10,t16_10_11,t16_10_12,t16_10_13,t16_10_14,t16_10_15,t16_10_16,t16_10_17,t16_10_18,t16_10_19,t16_10_20,t16_10_21,t16_10_22,t16_10_23]
def t16_10 : PartialAudit := .split 18 (4,false) k16_10
theorem q16_10 : zipQueryOK 89 p16_10 18 (4,false) = true := by decide
theorem ck16_10 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_10 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_10 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_10_00
  · exact c16_10_06
  · exact c16_10_12
  · exact c16_10_18
  · exact c16_10_01
  · exact c16_10_07
  · exact c16_10_13
  · exact c16_10_19
  · exact c16_10_02
  · exact c16_10_08
  · exact c16_10_14
  · exact c16_10_20
  · exact c16_10_03
  · exact c16_10_09
  · exact c16_10_15
  · exact c16_10_21
  · exact c16_10_04
  · exact c16_10_10
  · exact c16_10_16
  · exact c16_10_22
  · exact c16_10_05
  · exact c16_10_11
  · exact c16_10_17
  · exact c16_10_23
theorem c16_10 : canonicalCheck 89 p16_10 5 t16_10 = true := by
  simp only [t16_10,canonicalCheck,q16_10,Bool.true_and]
  exact allMoves_of _ ck16_10
theorem nr16_10 : canonicalResiduals p16_10 5 t16_10 = [] := by
  unfold t16_10
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_10_00
  · exact nr16_10_06
  · exact nr16_10_12
  · exact nr16_10_18
  · exact nr16_10_01
  · exact nr16_10_07
  · exact nr16_10_13
  · exact nr16_10_19
  · exact nr16_10_02
  · exact nr16_10_08
  · exact nr16_10_14
  · exact nr16_10_20
  · exact nr16_10_03
  · exact nr16_10_09
  · exact nr16_10_15
  · exact nr16_10_21
  · exact nr16_10_04
  · exact nr16_10_10
  · exact nr16_10_16
  · exact nr16_10_22
  · exact nr16_10_05
  · exact nr16_10_11
  · exact nr16_10_17
  · exact nr16_10_23
end BB6.Agent19Raw40.Raw40C1LC1RA
