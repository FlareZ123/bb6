import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p17 := refine p (2,true) (some ⟨true,false,5⟩)
def t17 : PartialAudit := .unresolved
theorem c17 : canonicalCheck 89 p17 6 t17 = true := by decide +kernel
abbrev p18 := refine p (2,true) (some ⟨true,true,0⟩)
def t18 : PartialAudit := .closed (.cycle 11 2 true (0))
theorem c18 : canonicalCheck 89 p18 4 t18 = true := by decide +kernel
theorem nr18 : canonicalResiduals p18 4 t18 = [] := by decide +kernel
abbrev p19 := refine p (2,true) (some ⟨true,true,1⟩)
def t19 : PartialAudit := .closed (.cycle 10 18 true (0))
theorem c19 : canonicalCheck 89 p19 4 t19 = true := by decide +kernel
theorem nr19 : canonicalResiduals p19 4 t19 = [] := by decide +kernel
abbrev p20 := refine p (2,true) (some ⟨true,true,2⟩)
def t20 : PartialAudit := .closed (.cycle 12 10 true (0))
theorem c20 : canonicalCheck 89 p20 4 t20 = true := by decide +kernel
theorem nr20 : canonicalResiduals p20 4 t20 = [] := by decide +kernel
abbrev p21 := refine p (2,true) (some ⟨true,true,3⟩)
def t21 : PartialAudit := .closed (.cycle 5 11 false (1))
theorem c21 : canonicalCheck 89 p21 4 t21 = true := by decide +kernel
theorem nr21 : canonicalResiduals p21 4 t21 = [] := by decide +kernel
abbrev p22_00 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,false,0⟩)
def t22_00 : PartialAudit := .closed (.cycle 11 38 false (3))
theorem c22_00 : canonicalCheck 89 p22_00 5 t22_00 = true := by decide +kernel
theorem nr22_00 : canonicalResiduals p22_00 5 t22_00 = [] := by decide +kernel
abbrev p22_01 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,false,1⟩)
def t22_01 : PartialAudit := .closed (.cycle 20 18 true (2))
theorem c22_01 : canonicalCheck 89 p22_01 5 t22_01 = true := by decide +kernel
theorem nr22_01 : canonicalResiduals p22_01 5 t22_01 = [] := by decide +kernel
abbrev p22_02 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,false,2⟩)
abbrev p22_02_00 := refine p22_02 (4,false) (some ⟨false,false,0⟩)
def t22_02_00 : PartialAudit := .closed (.cycle 11 52 false (3))
theorem c22_02_00 : canonicalCheck 89 p22_02_00 5 t22_02_00 = true := by decide +kernel
theorem nr22_02_00 : canonicalResiduals p22_02_00 5 t22_02_00 = [] := by decide +kernel
abbrev p22_02_01 := refine p22_02 (4,false) (some ⟨false,false,1⟩)
def t22_02_01 : PartialAudit := .closed (.cycle 24 22 true (2))
theorem c22_02_01 : canonicalCheck 89 p22_02_01 5 t22_02_01 = true := by decide +kernel
theorem nr22_02_01 : canonicalResiduals p22_02_01 5 t22_02_01 = [] := by decide +kernel
abbrev p22_02_02 := refine p22_02 (4,false) (some ⟨false,false,2⟩)
def t22_02_02 : PartialAudit := .closed (.cycle 14 2 true (0))
theorem c22_02_02 : canonicalCheck 89 p22_02_02 5 t22_02_02 = true := by decide +kernel
theorem nr22_02_02 : canonicalResiduals p22_02_02 5 t22_02_02 = [] := by decide +kernel
abbrev p22_02_03 := refine p22_02 (4,false) (some ⟨false,false,3⟩)
def t22_02_03 : PartialAudit := .closed (.cycle 5 11 false (1))
theorem c22_02_03 : canonicalCheck 89 p22_02_03 5 t22_02_03 = true := by decide +kernel
theorem nr22_02_03 : canonicalResiduals p22_02_03 5 t22_02_03 = [] := by decide +kernel
abbrev p22_02_04 := refine p22_02 (4,false) (some ⟨false,false,4⟩)
def t22_02_04 : PartialAudit := .closed (.cycle 21 1 false (-1))
theorem c22_02_04 : canonicalCheck 89 p22_02_04 5 t22_02_04 = true := by decide +kernel
theorem nr22_02_04 : canonicalResiduals p22_02_04 5 t22_02_04 = [] := by decide +kernel
abbrev p22_02_05 := refine p22_02 (4,false) (some ⟨false,false,5⟩)
def t22_02_05 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.cycle 0 41 false (3),
.cycle 22 27 true (0),
.cycle 21 1 false (-1),
.cycle 24 15 false (3),
.cycle 19 1 false (-1),
.last 18 (5,false),
.cycle 0 25 true (-1),
.cycle 20 17 true (2),
.cycle 8 23 true (-1),
.cycle 8 11 false (1),
.last 18 (5,false),
.last 17 (5,false),
.cycle 6 11 false (1),
.cycle 14 11 false (1),
.cycle 11 52 false (3),
.cycle 8 9 false (1),
.cycle 19 1 false (-1),
.last 18 (5,false),
.cycle 25 22 true (2),
.cycle 20 21 true (1),
.cycle 27 26 true (0),
.cycle 4 13 false (2),
.cycle 15 2 true (0),
.last 17 (5,false)]))
theorem c22_02_05 : canonicalCheck 89 p22_02_05 6 t22_02_05 = true := by decide +kernel
theorem nr22_02_05 : canonicalResiduals p22_02_05 6 t22_02_05 = [] := by decide +kernel
abbrev p22_02_06 := refine p22_02 (4,false) (some ⟨false,true,0⟩)
def t22_02_06 : PartialAudit := .closed (.cycle 0 26 true (-1))
theorem c22_02_06 : canonicalCheck 89 p22_02_06 5 t22_02_06 = true := by decide +kernel
theorem nr22_02_06 : canonicalResiduals p22_02_06 5 t22_02_06 = [] := by decide +kernel
abbrev p22_02_07 := refine p22_02 (4,false) (some ⟨false,true,1⟩)
def t22_02_07 : PartialAudit := .closed (.cycle 28 18 true (4))
theorem c22_02_07 : canonicalCheck 89 p22_02_07 5 t22_02_07 = true := by decide +kernel
theorem nr22_02_07 : canonicalResiduals p22_02_07 5 t22_02_07 = [] := by decide +kernel
abbrev p22_02_08 := refine p22_02 (4,false) (some ⟨false,true,2⟩)
def t22_02_08 : PartialAudit := .closed (.cycle 8 16 true (-1))
theorem c22_02_08 : canonicalCheck 89 p22_02_08 5 t22_02_08 = true := by decide +kernel
theorem nr22_02_08 : canonicalResiduals p22_02_08 5 t22_02_08 = [] := by decide +kernel
abbrev p22_02_09 := refine p22_02 (4,false) (some ⟨false,true,3⟩)
def t22_02_09 : PartialAudit := .closed (.cycle 24 22 true (0))
theorem c22_02_09 : canonicalCheck 89 p22_02_09 5 t22_02_09 = true := by decide +kernel
theorem nr22_02_09 : canonicalResiduals p22_02_09 5 t22_02_09 = [] := by decide +kernel
abbrev p22_02_10 := refine p22_02 (4,false) (some ⟨false,true,4⟩)
def t22_02_10 : PartialAudit := .closed (.cycle 2 15 false (3))
theorem c22_02_10 : canonicalCheck 89 p22_02_10 5 t22_02_10 = true := by decide +kernel
theorem nr22_02_10 : canonicalResiduals p22_02_10 5 t22_02_10 = [] := by decide +kernel
abbrev p22_02_11 := refine p22_02 (4,false) (some ⟨false,true,5⟩)
def t22_02_11 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 21 (5,false),
.last 44 (5,false),
.cycle 2 15 false (3),
.cycle 4 13 false (2),
.last 18 (5,false),
.last 17 (5,false),
.last 44 (5,false),
.last 36 (5,false),
.last 19 (5,false),
.last 40 (5,false),
.cycle 3 17 false (3),
.last 18 (5,false),
.last 24 (5,false),
.last 22 (5,false),
.last 26 (5,false),
.cycle 4 13 false (2),
.cycle 15 2 true (1),
.last 17 (5,false),
.last 22 (5,false),
.last 36 (5,false),
.last 19 (5,false),
.last 28 (5,false),
.last 20 (5,false),
.last 18 (5,false)]))
theorem c22_02_11 : canonicalCheck 89 p22_02_11 6 t22_02_11 = true := by decide +kernel
theorem nr22_02_11 : canonicalResiduals p22_02_11 6 t22_02_11 = [] := by decide +kernel
abbrev p22_02_12 := refine p22_02 (4,false) (some ⟨true,false,0⟩)
def t22_02_12 : PartialAudit := .closed (.cycle 6 15 false (1))
theorem c22_02_12 : canonicalCheck 89 p22_02_12 5 t22_02_12 = true := by decide +kernel
theorem nr22_02_12 : canonicalResiduals p22_02_12 5 t22_02_12 = [] := by decide +kernel
abbrev p22_02_13 := refine p22_02 (4,false) (some ⟨true,false,1⟩)
def t22_02_13 : PartialAudit := .closed (.cycle 10 6 true (0))
theorem c22_02_13 : canonicalCheck 89 p22_02_13 5 t22_02_13 = true := by decide +kernel
theorem nr22_02_13 : canonicalResiduals p22_02_13 5 t22_02_13 = [] := by decide +kernel
abbrev p22_02_14 := refine p22_02 (4,false) (some ⟨true,false,2⟩)
def t22_02_14 : PartialAudit := .closed (.cycle 12 4 true (0))
theorem c22_02_14 : canonicalCheck 89 p22_02_14 5 t22_02_14 = true := by decide +kernel
theorem nr22_02_14 : canonicalResiduals p22_02_14 5 t22_02_14 = [] := by decide +kernel
abbrev p22_02_15 := refine p22_02 (4,false) (some ⟨true,false,3⟩)
def t22_02_15 : PartialAudit := .closed (.cycle 5 11 false (1))
theorem c22_02_15 : canonicalCheck 89 p22_02_15 5 t22_02_15 = true := by decide +kernel
theorem nr22_02_15 : canonicalResiduals p22_02_15 5 t22_02_15 = [] := by decide +kernel
abbrev p22_02_16 := refine p22_02 (4,false) (some ⟨true,false,4⟩)
def t22_02_16 : PartialAudit := .closed (.cycle 21 1 false (-1))
theorem c22_02_16 : canonicalCheck 89 p22_02_16 5 t22_02_16 = true := by decide +kernel
theorem nr22_02_16 : canonicalResiduals p22_02_16 5 t22_02_16 = [] := by decide +kernel
abbrev p22_02_17 := refine p22_02 (4,false) (some ⟨true,false,5⟩)
def t22_02_17 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 1088, 4096, 4096, 128, 256, 8, 1088, 1088, 4096, 4096],[64, 64, 1024, 64, 1088, 256, 1088, 64, 1024, 1088, 1088, 1216, 4096],6192⟩,
.cycle 9 42 true (-1),
.cycle 21 1 false (-1),
.cycle 35 1 false (-3),
.cycle 19 1 false (-1),
.last 18 (5,false),
.cycle 6 50 true (-1),
.cycle 10 34 true (0),
.cycle 24 3 true (2),
.cycle 8 42 true (-1),
.cycle 8 13 false (1),
.last 20 (5,false),
.cycle 6 11 false (1),
.cycle 12 13 false (1),
.cycle 7 15 false (1),
.cycle 8 9 false (1),
.cycle 19 1 false (-1),
.last 18 (5,false),
.cycle 11 6 true (0),
.cycle 10 34 true (0),
.cycle 24 3 true (2),
.cycle 5 19 false (1),
.cycle 13 4 true (0),
.last 20 (5,false)]))
theorem c22_02_17 : canonicalCheck 89 p22_02_17 6 t22_02_17 = true := by decide +kernel
theorem nr22_02_17 : canonicalResiduals p22_02_17 6 t22_02_17 = [] := by decide +kernel
abbrev p22_02_18 := refine p22_02 (4,false) (some ⟨true,true,0⟩)
def t22_02_18 : PartialAudit := .closed (.cycle 11 26 true (0))
theorem c22_02_18 : canonicalCheck 89 p22_02_18 5 t22_02_18 = true := by decide +kernel
theorem nr22_02_18 : canonicalResiduals p22_02_18 5 t22_02_18 = [] := by decide +kernel
abbrev p22_02_19 := refine p22_02 (4,false) (some ⟨true,true,1⟩)
def t22_02_19 : PartialAudit := .closed (.cycle 22 18 true (2))
theorem c22_02_19 : canonicalCheck 89 p22_02_19 5 t22_02_19 = true := by decide +kernel
theorem nr22_02_19 : canonicalResiduals p22_02_19 5 t22_02_19 = [] := by decide +kernel
abbrev p22_02_20 := refine p22_02 (4,false) (some ⟨true,true,2⟩)
def t22_02_20 : PartialAudit := .closed (.cycle 18 15 true (1))
theorem c22_02_20 : canonicalCheck 89 p22_02_20 5 t22_02_20 = true := by decide +kernel
theorem nr22_02_20 : canonicalResiduals p22_02_20 5 t22_02_20 = [] := by decide +kernel
abbrev p22_02_21 := refine p22_02 (4,false) (some ⟨true,true,3⟩)
def t22_02_21 : PartialAudit := .closed (.cycle 11 6 true (0))
theorem c22_02_21 : canonicalCheck 89 p22_02_21 5 t22_02_21 = true := by decide +kernel
theorem nr22_02_21 : canonicalResiduals p22_02_21 5 t22_02_21 = [] := by decide +kernel
abbrev p22_02_22 := refine p22_02 (4,false) (some ⟨true,true,4⟩)
def t22_02_22 : PartialAudit := .closed (.cycle 21 1 true (3))
theorem c22_02_22 : canonicalCheck 89 p22_02_22 5 t22_02_22 = true := by decide +kernel
theorem nr22_02_22 : canonicalResiduals p22_02_22 5 t22_02_22 = [] := by decide +kernel
abbrev p22_02_23 := refine p22_02 (4,false) (some ⟨true,true,5⟩)
def t22_02_23 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 22 (5,false),
.last 40 (5,false),
.last 22 (5,false),
.last 35 (5,false),
.last 20 (5,false),
.last 20 (5,false),
.last 44 (5,false),
.last 36 (5,false),
.last 19 (5,false),
.last 40 (5,false),
.cycle 2 27 false (3),
.last 18 (5,false),
.cycle 11 6 true (0),
.last 30 (5,false),
.last 26 (5,false),
.cycle 5 19 false (2),
.cycle 13 4 true (0),
.last 20 (5,false),
.last 22 (5,false),
.last 36 (5,false),
.last 19 (5,false),
.cycle 11 15 true (0),
.last 20 (5,false),
.last 18 (5,false)]))
theorem c22_02_23 : canonicalCheck 89 p22_02_23 6 t22_02_23 = true := by decide +kernel
theorem nr22_02_23 : canonicalResiduals p22_02_23 6 t22_02_23 = [] := by decide +kernel
def k22_02 : Move → PartialAudit := byPartialMove [t22_02_00,t22_02_01,t22_02_02,t22_02_03,t22_02_04,t22_02_05,t22_02_06,t22_02_07,t22_02_08,t22_02_09,t22_02_10,t22_02_11,t22_02_12,t22_02_13,t22_02_14,t22_02_15,t22_02_16,t22_02_17,t22_02_18,t22_02_19,t22_02_20,t22_02_21,t22_02_22,t22_02_23]
def t22_02 : PartialAudit := .split 15 (4,false) k22_02
theorem q22_02 : zipQueryOK 89 p22_02 15 (4,false) = true := by decide
theorem ck22_02 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p22_02 (4,false) (some m)) (max 5 (m.next.val+1)) (k22_02 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_02_00
  · exact c22_02_06
  · exact c22_02_12
  · exact c22_02_18
  · exact c22_02_01
  · exact c22_02_07
  · exact c22_02_13
  · exact c22_02_19
  · exact c22_02_02
  · exact c22_02_08
  · exact c22_02_14
  · exact c22_02_20
  · exact c22_02_03
  · exact c22_02_09
  · exact c22_02_15
  · exact c22_02_21
  · exact c22_02_04
  · exact c22_02_10
  · exact c22_02_16
  · exact c22_02_22
  · exact c22_02_05
  · exact c22_02_11
  · exact c22_02_17
  · exact c22_02_23
theorem c22_02 : canonicalCheck 89 p22_02 5 t22_02 = true := by
  simp only [t22_02,canonicalCheck,q22_02,Bool.true_and]
  exact allMoves_of _ ck22_02
theorem nr22_02 : canonicalResiduals p22_02 5 t22_02 = [] := by
  unfold t22_02
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_02_00
  · exact nr22_02_06
  · exact nr22_02_12
  · exact nr22_02_18
  · exact nr22_02_01
  · exact nr22_02_07
  · exact nr22_02_13
  · exact nr22_02_19
  · exact nr22_02_02
  · exact nr22_02_08
  · exact nr22_02_14
  · exact nr22_02_20
  · exact nr22_02_03
  · exact nr22_02_09
  · exact nr22_02_15
  · exact nr22_02_21
  · exact nr22_02_04
  · exact nr22_02_10
  · exact nr22_02_16
  · exact nr22_02_22
  · exact nr22_02_05
  · exact nr22_02_11
  · exact nr22_02_17
  · exact nr22_02_23
abbrev p22_03 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,false,3⟩)
def t22_03 : PartialAudit := .closed (.cycle 5 9 false (1))
theorem c22_03 : canonicalCheck 89 p22_03 5 t22_03 = true := by decide +kernel
theorem nr22_03 : canonicalResiduals p22_03 5 t22_03 = [] := by decide +kernel
abbrev p22_04 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨false,false,4⟩)
abbrev p22_04_00 := refine p22_04 (4,false) (some ⟨false,false,0⟩)
def t22_04_00 : PartialAudit := .closed (.cycle 0 17 false (3))
theorem c22_04_00 : canonicalCheck 89 p22_04_00 5 t22_04_00 = true := by decide +kernel
theorem nr22_04_00 : canonicalResiduals p22_04_00 5 t22_04_00 = [] := by decide +kernel
abbrev p22_04_01 := refine p22_04 (4,false) (some ⟨false,false,1⟩)
def t22_04_01 : PartialAudit := .closed (.cycle 8 13 false (1))
theorem c22_04_01 : canonicalCheck 89 p22_04_01 5 t22_04_01 = true := by decide +kernel
theorem nr22_04_01 : canonicalResiduals p22_04_01 5 t22_04_01 = [] := by decide +kernel
abbrev p22_04_02 := refine p22_04 (4,false) (some ⟨false,false,2⟩)
def t22_04_02 : PartialAudit := .closed (.cycle 18 1 false (-2))
theorem c22_04_02 : canonicalCheck 89 p22_04_02 5 t22_04_02 = true := by decide +kernel
theorem nr22_04_02 : canonicalResiduals p22_04_02 5 t22_04_02 = [] := by decide +kernel
abbrev p22_04_03 := refine p22_04 (4,false) (some ⟨false,false,3⟩)
def t22_04_03 : PartialAudit := .closed (.cycle 17 1 false (-3))
theorem c22_04_03 : canonicalCheck 89 p22_04_03 5 t22_04_03 = true := by decide +kernel
theorem nr22_04_03 : canonicalResiduals p22_04_03 5 t22_04_03 = [] := by decide +kernel
abbrev p22_04_04 := refine p22_04 (4,false) (some ⟨false,false,4⟩)
def t22_04_04 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c22_04_04 : canonicalCheck 89 p22_04_04 5 t22_04_04 = true := by decide +kernel
theorem nr22_04_04 : canonicalResiduals p22_04_04 5 t22_04_04 = [] := by decide +kernel
abbrev p22_04_05 := refine p22_04 (4,false) (some ⟨false,false,5⟩)
def t22_04_05 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 0 18 false (3),
.cycle 8 14 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 0 18 false (3),
.cycle 8 14 false (1),
.cycle 19 1 false (-1),
.cycle 18 1 false (-2),
.cycle 16 2 true (-3),
.last 22 (5,true),
.cycle 11 15 false (1),
.last 21 (5,true),
.cycle 11 17 false (1),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 13 28 false (1),
.cycle 1 17 false (3),
.cycle 8 13 false (1),
.cycle 8 11 false (1),
.last 19 (5,true),
.last 22 (5,true)]))
theorem c22_04_05 : canonicalCheck 89 p22_04_05 6 t22_04_05 = true := by decide +kernel
theorem nr22_04_05 : canonicalResiduals p22_04_05 6 t22_04_05 = [] := by decide +kernel
abbrev p22_04_06 := refine p22_04 (4,false) (some ⟨false,true,0⟩)
def t22_04_06 : PartialAudit := .closed (.cycle 0 31 false (3))
theorem c22_04_06 : canonicalCheck 89 p22_04_06 5 t22_04_06 = true := by decide +kernel
theorem nr22_04_06 : canonicalResiduals p22_04_06 5 t22_04_06 = [] := by decide +kernel
abbrev p22_04_07 := refine p22_04 (4,false) (some ⟨false,true,1⟩)
def t22_04_07 : PartialAudit := .closed (.cycle 8 13 false (1))
theorem c22_04_07 : canonicalCheck 89 p22_04_07 5 t22_04_07 = true := by decide +kernel
theorem nr22_04_07 : canonicalResiduals p22_04_07 5 t22_04_07 = [] := by decide +kernel
abbrev p22_04_08 := refine p22_04 (4,false) (some ⟨false,true,2⟩)
def t22_04_08 : PartialAudit := .closed (.cycle 18 1 false (0))
theorem c22_04_08 : canonicalCheck 89 p22_04_08 5 t22_04_08 = true := by decide +kernel
theorem nr22_04_08 : canonicalResiduals p22_04_08 5 t22_04_08 = [] := by decide +kernel
abbrev p22_04_09 := refine p22_04 (4,false) (some ⟨false,true,3⟩)
def t22_04_09 : PartialAudit := .closed (.cycle 17 1 false (-1))
theorem c22_04_09 : canonicalCheck 89 p22_04_09 5 t22_04_09 = true := by decide +kernel
theorem nr22_04_09 : canonicalResiduals p22_04_09 5 t22_04_09 = [] := by decide +kernel
abbrev p22_04_10 := refine p22_04 (4,false) (some ⟨false,true,4⟩)
def t22_04_10 : PartialAudit := .closed (.cycle 24 1 true (2))
theorem c22_04_10 : canonicalCheck 89 p22_04_10 5 t22_04_10 = true := by decide +kernel
theorem nr22_04_10 : canonicalResiduals p22_04_10 5 t22_04_10 = [] := by decide +kernel
abbrev p22_04_11 := refine p22_04 (4,false) (some ⟨false,true,5⟩)
def t22_04_11 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 0 18 false (3),
.cycle 8 14 false (1),
.cycle 19 1 false (-1),
.cycle 18 1 false (-2),
.cycle 16 2 true (-2),
.cycle 17 1 false (-1),
.cycle 0 27 true (-2),
.cycle 8 114 true (-2),
.cycle 19 1 false (1),
.cycle 18 1 false (0),
.cycle 24 2 true (2),
.last 20 (5,true),
.cycle 11 28 false (3),
.cycle 48 4 true (-4),
.cycle 11 32 false (3),
.cycle 18 1 false (-2),
.last 19 (5,true),
.cycle 17 1 false (-1),
.far false 5 ⟨0,[0, 1, 0, 2, 0, 3, 4, 0, 0, 1],[128, 256, 8, 135540817, 32, 64, 8192, 16384, 8, 135540801, 32, 4096, 524288, 1048576, 8, 135540817, 32, 262144, 2, 4, 134217728, 134217728, 536870912, 1, 128, 256, 8, 64, 32, 64, 1073741824],[266305, 64, 1024, 266305, 64, 1073741824, 8192, 4096, 65536, 135540801, 8192, 1073741824, 1048576, 262144, 4194304, 262144, 1048576, 1073741824, 134217728, 1, 16, 16, 134217728, 1073741824, 64, 64, 1024, 64, 64, 1073741824, 1073741824],1073741824⟩,
.cycle 1 31 false (3),
.cycle 8 13 false (1),
.cycle 8 11 false (1),
.last 25 (5,true),
.last 20 (5,true)]))
theorem c22_04_11 : canonicalCheck 89 p22_04_11 6 t22_04_11 = true := by decide +kernel
theorem nr22_04_11 : canonicalResiduals p22_04_11 6 t22_04_11 = [] := by decide +kernel
abbrev p22_04_12 := refine p22_04 (4,false) (some ⟨true,false,0⟩)
def t22_04_12 : PartialAudit := .closed (.cycle 11 32 false (3))
theorem c22_04_12 : canonicalCheck 89 p22_04_12 5 t22_04_12 = true := by decide +kernel
theorem nr22_04_12 : canonicalResiduals p22_04_12 5 t22_04_12 = [] := by decide +kernel
abbrev p22_04_13 := refine p22_04 (4,false) (some ⟨true,false,1⟩)
def t22_04_13 : PartialAudit := .closed (.cycle 10 10 false (1))
theorem c22_04_13 : canonicalCheck 89 p22_04_13 5 t22_04_13 = true := by decide +kernel
theorem nr22_04_13 : canonicalResiduals p22_04_13 5 t22_04_13 = [] := by decide +kernel
abbrev p22_04_14 := refine p22_04 (4,false) (some ⟨true,false,2⟩)
def t22_04_14 : PartialAudit := .closed (.cycle 11 36 false (3))
theorem c22_04_14 : canonicalCheck 89 p22_04_14 5 t22_04_14 = true := by decide +kernel
theorem nr22_04_14 : canonicalResiduals p22_04_14 5 t22_04_14 = [] := by decide +kernel
abbrev p22_04_15 := refine p22_04 (4,false) (some ⟨true,false,3⟩)
def t22_04_15 : PartialAudit := .closed (.cycle 17 1 false (-3))
theorem c22_04_15 : canonicalCheck 89 p22_04_15 5 t22_04_15 = true := by decide +kernel
theorem nr22_04_15 : canonicalResiduals p22_04_15 5 t22_04_15 = [] := by decide +kernel
abbrev p22_04_16 := refine p22_04 (4,false) (some ⟨true,false,4⟩)
def t22_04_16 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c22_04_16 : canonicalCheck 89 p22_04_16 5 t22_04_16 = true := by decide +kernel
theorem nr22_04_16 : canonicalResiduals p22_04_16 5 t22_04_16 = [] := by decide +kernel
abbrev p22_04_17 := refine p22_04 (4,false) (some ⟨true,false,5⟩)
def t22_04_17 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.last 22 (5,true),
.cycle 35 19 false (-1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 11 40 false (3),
.cycle 28 24 false (2),
.last 20 (5,true),
.cycle 11 36 false (3),
.cycle 15 3 false (-1),
.last 18 (5,true),
.cycle 9 9 false (1),
.cycle 12 7 false (1),
.cycle 7 11 false (1),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 14 6 false (0),
.cycle 11 32 false (3),
.last 20 (5,true),
.cycle 5 13 false (1),
.cycle 14 4 false (0),
.last 18 (5,true)]))
theorem c22_04_17 : canonicalCheck 89 p22_04_17 6 t22_04_17 = true := by decide +kernel
theorem nr22_04_17 : canonicalResiduals p22_04_17 6 t22_04_17 = [] := by decide +kernel
abbrev p22_04_18 := refine p22_04 (4,false) (some ⟨true,true,0⟩)
def t22_04_18 : PartialAudit := .closed (.cycle 26 20 false (2))
theorem c22_04_18 : canonicalCheck 89 p22_04_18 5 t22_04_18 = true := by decide +kernel
theorem nr22_04_18 : canonicalResiduals p22_04_18 5 t22_04_18 = [] := by decide +kernel
abbrev p22_04_19 := refine p22_04 (4,false) (some ⟨true,true,1⟩)
def t22_04_19 : PartialAudit := .closed (.cycle 1 16 false (3))
theorem c22_04_19 : canonicalCheck 89 p22_04_19 5 t22_04_19 = true := by decide +kernel
theorem nr22_04_19 : canonicalResiduals p22_04_19 5 t22_04_19 = [] := by decide +kernel
abbrev p22_04_20 := refine p22_04 (4,false) (some ⟨true,true,2⟩)
def t22_04_20 : PartialAudit := .closed (.cycle 8 12 false (1))
theorem c22_04_20 : canonicalCheck 89 p22_04_20 5 t22_04_20 = true := by decide +kernel
theorem nr22_04_20 : canonicalResiduals p22_04_20 5 t22_04_20 = [] := by decide +kernel
abbrev p22_04_21 := refine p22_04 (4,false) (some ⟨true,true,3⟩)
def t22_04_21 : PartialAudit := .closed (.cycle 8 10 false (1))
theorem c22_04_21 : canonicalCheck 89 p22_04_21 5 t22_04_21 = true := by decide +kernel
theorem nr22_04_21 : canonicalResiduals p22_04_21 5 t22_04_21 = [] := by decide +kernel
abbrev p22_04_22 := refine p22_04 (4,false) (some ⟨true,true,4⟩)
def t22_04_22 : PartialAudit := .closed (.cycle 38 1 true (-4))
theorem c22_04_22 : canonicalCheck 89 p22_04_22 5 t22_04_22 = true := by decide +kernel
theorem nr22_04_22 : canonicalResiduals p22_04_22 5 t22_04_22 = [] := by decide +kernel
abbrev p22_04_23 := refine p22_04 (4,false) (some ⟨true,true,5⟩)
def t22_04_23 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 11 40 false (3),
.cycle 28 24 false (2),
.last 26 (5,true),
.cycle 11 36 false (3),
.cycle 15 3 false (-1),
.last 18 (5,true),
.cycle 21 54 false (4),
.cycle 41 15 false (1),
.cycle 8 14 false (1),
.cycle 8 12 false (1),
.cycle 24 2 true (2),
.last 20 (5,true),
.cycle 6 12 false (1),
.cycle 14 7 false (0),
.cycle 14 5 false (0),
.cycle 8 10 false (1),
.cycle 15 3 false (-1),
.last 18 (5,true),
.cycle 11 24 false (3),
.cycle 26 20 false (2),
.cycle 2 16 false (3),
.cycle 4 14 false (2),
.cycle 38 2 true (-4),
.last 20 (5,true)]))
theorem c22_04_23 : canonicalCheck 89 p22_04_23 6 t22_04_23 = true := by decide +kernel
theorem nr22_04_23 : canonicalResiduals p22_04_23 6 t22_04_23 = [] := by decide +kernel
def k22_04 : Move → PartialAudit := byPartialMove [t22_04_00,t22_04_01,t22_04_02,t22_04_03,t22_04_04,t22_04_05,t22_04_06,t22_04_07,t22_04_08,t22_04_09,t22_04_10,t22_04_11,t22_04_12,t22_04_13,t22_04_14,t22_04_15,t22_04_16,t22_04_17,t22_04_18,t22_04_19,t22_04_20,t22_04_21,t22_04_22,t22_04_23]
def t22_04 : PartialAudit := .split 16 (4,false) k22_04
theorem q22_04 : zipQueryOK 89 p22_04 16 (4,false) = true := by decide
theorem ck22_04 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p22_04 (4,false) (some m)) (max 5 (m.next.val+1)) (k22_04 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_04_00
  · exact c22_04_06
  · exact c22_04_12
  · exact c22_04_18
  · exact c22_04_01
  · exact c22_04_07
  · exact c22_04_13
  · exact c22_04_19
  · exact c22_04_02
  · exact c22_04_08
  · exact c22_04_14
  · exact c22_04_20
  · exact c22_04_03
  · exact c22_04_09
  · exact c22_04_15
  · exact c22_04_21
  · exact c22_04_04
  · exact c22_04_10
  · exact c22_04_16
  · exact c22_04_22
  · exact c22_04_05
  · exact c22_04_11
  · exact c22_04_17
  · exact c22_04_23
theorem c22_04 : canonicalCheck 89 p22_04 5 t22_04 = true := by
  simp only [t22_04,canonicalCheck,q22_04,Bool.true_and]
  exact allMoves_of _ ck22_04
theorem nr22_04 : canonicalResiduals p22_04 5 t22_04 = [] := by
  unfold t22_04
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_04_00
  · exact nr22_04_06
  · exact nr22_04_12
  · exact nr22_04_18
  · exact nr22_04_01
  · exact nr22_04_07
  · exact nr22_04_13
  · exact nr22_04_19
  · exact nr22_04_02
  · exact nr22_04_08
  · exact nr22_04_14
  · exact nr22_04_20
  · exact nr22_04_03
  · exact nr22_04_09
  · exact nr22_04_15
  · exact nr22_04_21
  · exact nr22_04_04
  · exact nr22_04_10
  · exact nr22_04_16
  · exact nr22_04_22
  · exact nr22_04_05
  · exact nr22_04_11
  · exact nr22_04_17
  · exact nr22_04_23
end BB6.Agent19Raw40.Raw40C1LC1RA
