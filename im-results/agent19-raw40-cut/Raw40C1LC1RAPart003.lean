import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p4_16 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,4⟩)
abbrev p4_16_00 := refine p4_16 (4,false) (some ⟨false,false,0⟩)
def t4_16_00 : PartialAudit := .closed (.cycle 13 6 false (-1))
theorem c4_16_00 : canonicalCheck 89 p4_16_00 5 t4_16_00 = true := by decide +kernel
theorem nr4_16_00 : canonicalResiduals p4_16_00 5 t4_16_00 = [] := by decide +kernel
abbrev p4_16_01 := refine p4_16 (4,false) (some ⟨false,false,1⟩)
def t4_16_01 : PartialAudit := .closed (.cycle 26 10 false (-2))
theorem c4_16_01 : canonicalCheck 89 p4_16_01 5 t4_16_01 = true := by decide +kernel
theorem nr4_16_01 : canonicalResiduals p4_16_01 5 t4_16_01 = [] := by decide +kernel
abbrev p4_16_02 := refine p4_16 (4,false) (some ⟨false,false,2⟩)
def t4_16_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c4_16_02 : canonicalCheck 89 p4_16_02 5 t4_16_02 = true := by decide +kernel
theorem nr4_16_02 : canonicalResiduals p4_16_02 5 t4_16_02 = [] := by decide +kernel
abbrev p4_16_03 := refine p4_16 (4,false) (some ⟨false,false,3⟩)
def t4_16_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_16_03 : canonicalCheck 89 p4_16_03 5 t4_16_03 = true := by decide +kernel
theorem nr4_16_03 : canonicalResiduals p4_16_03 5 t4_16_03 = [] := by decide +kernel
abbrev p4_16_04 := refine p4_16 (4,false) (some ⟨false,false,4⟩)
def t4_16_04 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_16_04 : canonicalCheck 89 p4_16_04 5 t4_16_04 = true := by decide +kernel
theorem nr4_16_04 : canonicalResiduals p4_16_04 5 t4_16_04 = [] := by decide +kernel
abbrev p4_16_05 := refine p4_16 (4,false) (some ⟨false,false,5⟩)
def t4_16_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 28 13 false (-2),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 9 18 false (2),
.cycle 12 5 false (0),
.cycle 7 22 false (2),
.cycle 16 1 false (-2),
.cycle 14 2 true (-3),
.last 17 (5,true),
.cycle 26 11 false (-2),
.cycle 12 5 false (0),
.cycle 28 13 false (-2),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 24 8 false (-2),
.cycle 13 6 false (-1),
.cycle 26 10 false (-2),
.cycle 8 9 false (1),
.last 17 (5,true),
.last 17 (5,true)]))
theorem c4_16_05 : canonicalCheck 89 p4_16_05 6 t4_16_05 = true := by decide +kernel
theorem nr4_16_05 : canonicalResiduals p4_16_05 6 t4_16_05 = [] := by decide +kernel
abbrev p4_16_06 := refine p4_16 (4,false) (some ⟨false,true,0⟩)
def t4_16_06 : PartialAudit := .closed (.cycle 6 22 false (2))
theorem c4_16_06 : canonicalCheck 89 p4_16_06 5 t4_16_06 = true := by decide +kernel
theorem nr4_16_06 : canonicalResiduals p4_16_06 5 t4_16_06 = [] := by decide +kernel
abbrev p4_16_07 := refine p4_16 (4,false) (some ⟨false,true,1⟩)
def t4_16_07 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 2, 64, 64],[15, 1, 15, 15, 15, 64, 64],96⟩)
theorem c4_16_07 : canonicalCheck 89 p4_16_07 5 t4_16_07 = true := by decide +kernel
theorem nr4_16_07 : canonicalResiduals p4_16_07 5 t4_16_07 = [] := by decide +kernel
abbrev p4_16_08 := refine p4_16 (4,false) (some ⟨false,true,2⟩)
def t4_16_08 : PartialAudit := .closed (.cycle 18 1 false (0))
theorem c4_16_08 : canonicalCheck 89 p4_16_08 5 t4_16_08 = true := by decide +kernel
theorem nr4_16_08 : canonicalResiduals p4_16_08 5 t4_16_08 = [] := by decide +kernel
abbrev p4_16_09 := refine p4_16 (4,false) (some ⟨false,true,3⟩)
def t4_16_09 : PartialAudit := .closed (.cycle 8 18 false (2))
theorem c4_16_09 : canonicalCheck 89 p4_16_09 5 t4_16_09 = true := by decide +kernel
theorem nr4_16_09 : canonicalResiduals p4_16_09 5 t4_16_09 = [] := by decide +kernel
abbrev p4_16_10 := refine p4_16 (4,false) (some ⟨false,true,4⟩)
def t4_16_10 : PartialAudit := .closed (.cycle 13 2 true (-2))
theorem c4_16_10 : canonicalCheck 89 p4_16_10 5 t4_16_10 = true := by decide +kernel
theorem nr4_16_10 : canonicalResiduals p4_16_10 5 t4_16_10 = [] := by decide +kernel
abbrev p4_16_11 := refine p4_16 (4,false) (some ⟨false,true,5⟩)
def t4_16_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 25 7 false (-1),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 9 34 true (-2),
.cycle 17 22 true (-1),
.cycle 7 42 true (-2),
.cycle 16 1 false (0),
.last 25 (5,false),
.last 16 (5,false),
.cycle 9 18 false (2),
.cycle 12 5 false (0),
.cycle 7 22 false (2),
.cycle 16 1 false (-2),
.cycle 14 2 true (-2),
.last 16 (5,false),
.last 27 (5,false),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262272, 32, 16777216, 524288, 1048576, 32768, 17039488, 131072, 16777216, 8192, 16384, 32768, 18674120, 131072, 16777216, 128, 256, 8, 262272, 32, 16777216, 16777216],[262144, 64, 16777216, 262144, 128, 128, 17039360, 262144, 1048576, 262272, 262144, 524288, 18674120, 4096, 18674120, 18674120, 18674120, 8192, 128, 64, 128, 16777344, 128, 128, 16777216],30146418⟩,
.cycle 8 25 false (2),
.cycle 8 9 false (1),
.cycle 16 4 true (0),
.last 16 (5,false)]))
theorem c4_16_11 : canonicalCheck 89 p4_16_11 6 t4_16_11 = true := by decide +kernel
theorem nr4_16_11 : canonicalResiduals p4_16_11 6 t4_16_11 = [] := by decide +kernel
abbrev p4_16_12 := refine p4_16 (4,false) (some ⟨true,false,0⟩)
def t4_16_12 : PartialAudit := .closed (.cycle 9 6 false (1))
theorem c4_16_12 : canonicalCheck 89 p4_16_12 5 t4_16_12 = true := by decide +kernel
theorem nr4_16_12 : canonicalResiduals p4_16_12 5 t4_16_12 = [] := by decide +kernel
abbrev p4_16_13 := refine p4_16 (4,false) (some ⟨true,false,1⟩)
def t4_16_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c4_16_13 : canonicalCheck 89 p4_16_13 5 t4_16_13 = true := by decide +kernel
theorem nr4_16_13 : canonicalResiduals p4_16_13 5 t4_16_13 = [] := by decide +kernel
abbrev p4_16_14 := refine p4_16 (4,false) (some ⟨true,false,2⟩)
def t4_16_14 : PartialAudit := .closed (.cycle 7 8 false (1))
theorem c4_16_14 : canonicalCheck 89 p4_16_14 5 t4_16_14 = true := by decide +kernel
theorem nr4_16_14 : canonicalResiduals p4_16_14 5 t4_16_14 = [] := by decide +kernel
abbrev p4_16_15 := refine p4_16 (4,false) (some ⟨true,false,3⟩)
def t4_16_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_16_15 : canonicalCheck 89 p4_16_15 5 t4_16_15 = true := by decide +kernel
theorem nr4_16_15 : canonicalResiduals p4_16_15 5 t4_16_15 = [] := by decide +kernel
abbrev p4_16_16 := refine p4_16 (4,false) (some ⟨true,false,4⟩)
def t4_16_16 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_16_16 : canonicalCheck 89 p4_16_16 5 t4_16_16 = true := by decide +kernel
theorem nr4_16_16 : canonicalResiduals p4_16_16 5 t4_16_16 = [] := by decide +kernel
abbrev p4_16_17 := refine p4_16 (4,false) (some ⟨true,false,5⟩)
def t4_16_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 13 7 false (-1),
.cycle 13 11 false (-1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 6 10 false (1),
.cycle 30 14 false (-2),
.cycle 14 3 false (-2),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 14 4 false (-2),
.cycle 10 6 false (1),
.cycle 12 4 false (0),
.cycle 5 11 false (1),
.cycle 13 4 false (-1),
.last 16 (5,true)]))
theorem c4_16_17 : canonicalCheck 89 p4_16_17 6 t4_16_17 = true := by decide +kernel
theorem nr4_16_17 : canonicalResiduals p4_16_17 6 t4_16_17 = [] := by decide +kernel
abbrev p4_16_18 := refine p4_16 (4,false) (some ⟨true,true,0⟩)
def t4_16_18 : PartialAudit := .closed (.cycle 26 10 false (-2))
theorem c4_16_18 : canonicalCheck 89 p4_16_18 5 t4_16_18 = true := by decide +kernel
theorem nr4_16_18 : canonicalResiduals p4_16_18 5 t4_16_18 = [] := by decide +kernel
abbrev p4_16_19 := refine p4_16 (4,false) (some ⟨true,true,1⟩)
def t4_16_19 : PartialAudit := .closed (.cycle 10 14 false (2))
theorem c4_16_19 : canonicalCheck 89 p4_16_19 5 t4_16_19 = true := by decide +kernel
theorem nr4_16_19 : canonicalResiduals p4_16_19 5 t4_16_19 = [] := by decide +kernel
abbrev p4_16_20 := refine p4_16 (4,false) (some ⟨true,true,2⟩)
def t4_16_20 : PartialAudit := .closed (.cycle 12 3 false (0))
theorem c4_16_20 : canonicalCheck 89 p4_16_20 5 t4_16_20 = true := by decide +kernel
theorem nr4_16_20 : canonicalResiduals p4_16_20 5 t4_16_20 = [] := by decide +kernel
abbrev p4_16_21 := refine p4_16 (4,false) (some ⟨true,true,3⟩)
def t4_16_21 : PartialAudit := .closed (.cycle 5 10 false (1))
theorem c4_16_21 : canonicalCheck 89 p4_16_21 5 t4_16_21 = true := by decide +kernel
theorem nr4_16_21 : canonicalResiduals p4_16_21 5 t4_16_21 = [] := by decide +kernel
abbrev p4_16_22 := refine p4_16 (4,false) (some ⟨true,true,4⟩)
def t4_16_22 : PartialAudit := .closed (.cycle 13 3 false (-1))
theorem c4_16_22 : canonicalCheck 89 p4_16_22 5 t4_16_22 = true := by decide +kernel
theorem nr4_16_22 : canonicalResiduals p4_16_22 5 t4_16_22 = [] := by decide +kernel
abbrev p4_16_23 := refine p4_16 (4,false) (some ⟨true,true,5⟩)
def t4_16_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 25 14 false (-1),
.cycle 45 22 false (-1),
.last 18 (5,false),
.cycle 23 12 false (-1),
.cycle 13 3 false (-1),
.last 17 (5,false),
.cycle 9 34 true (-2),
.last 51 (5,false),
.cycle 7 42 true (-2),
.cycle 8 10 false (1),
.last 25 (5,false),
.last 16 (5,false),
.cycle 6 10 false (1),
.last 20 (5,false),
.last 18 (5,false),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 17 (5,false),
.cycle 11 14 false (2),
.cycle 39 18 false (-1),
.cycle 23 5 false (-1),
.cycle 4 12 false (2),
.cycle 20 5 false (0),
.last 16 (5,false)]))
theorem c4_16_23 : canonicalCheck 89 p4_16_23 6 t4_16_23 = true := by decide +kernel
theorem nr4_16_23 : canonicalResiduals p4_16_23 6 t4_16_23 = [] := by decide +kernel
def k4_16 : Move → PartialAudit := byPartialMove [t4_16_00,t4_16_01,t4_16_02,t4_16_03,t4_16_04,t4_16_05,t4_16_06,t4_16_07,t4_16_08,t4_16_09,t4_16_10,t4_16_11,t4_16_12,t4_16_13,t4_16_14,t4_16_15,t4_16_16,t4_16_17,t4_16_18,t4_16_19,t4_16_20,t4_16_21,t4_16_22,t4_16_23]
def t4_16 : PartialAudit := .split 14 (4,false) k4_16
theorem q4_16 : zipQueryOK 89 p4_16 14 (4,false) = true := by decide
theorem ck4_16 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p4_16 (4,false) (some m)) (max 5 (m.next.val+1)) (k4_16 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_16_00
  · exact c4_16_06
  · exact c4_16_12
  · exact c4_16_18
  · exact c4_16_01
  · exact c4_16_07
  · exact c4_16_13
  · exact c4_16_19
  · exact c4_16_02
  · exact c4_16_08
  · exact c4_16_14
  · exact c4_16_20
  · exact c4_16_03
  · exact c4_16_09
  · exact c4_16_15
  · exact c4_16_21
  · exact c4_16_04
  · exact c4_16_10
  · exact c4_16_16
  · exact c4_16_22
  · exact c4_16_05
  · exact c4_16_11
  · exact c4_16_17
  · exact c4_16_23
theorem c4_16 : canonicalCheck 89 p4_16 5 t4_16 = true := by
  simp only [t4_16,canonicalCheck,q4_16,Bool.true_and]
  exact allMoves_of _ ck4_16
theorem nr4_16 : canonicalResiduals p4_16 5 t4_16 = [] := by
  unfold t4_16
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_16_00
  · exact nr4_16_06
  · exact nr4_16_12
  · exact nr4_16_18
  · exact nr4_16_01
  · exact nr4_16_07
  · exact nr4_16_13
  · exact nr4_16_19
  · exact nr4_16_02
  · exact nr4_16_08
  · exact nr4_16_14
  · exact nr4_16_20
  · exact nr4_16_03
  · exact nr4_16_09
  · exact nr4_16_15
  · exact nr4_16_21
  · exact nr4_16_04
  · exact nr4_16_10
  · exact nr4_16_16
  · exact nr4_16_22
  · exact nr4_16_05
  · exact nr4_16_11
  · exact nr4_16_17
  · exact nr4_16_23
abbrev p4_17 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,5⟩)
abbrev p4_17_00 := refine p4_17 (5,false) (some ⟨false,false,0⟩)
def t4_17_00 : PartialAudit := .closed (.split 19 (5,true) (byMove [
.cycle 15 5 false (-1),
.cycle 27 42 true (-2),
.cycle 21 1 false (-3),
.cycle 20 1 false (-4),
.last 20 (4,false),
.cycle 0 37 false (3),
.cycle 27 50 true (-1),
.cycle 23 34 true (-1),
.last 21 (4,false),
.cycle 25 42 true (-1),
.cycle 13 7 false (-1),
.cycle 0 48 true (-3),
.cycle 9 11 false (1),
.cycle 12 9 false (0),
.cycle 7 13 false (1),
.cycle 20 1 false (-4),
.last 20 (4,false),
.cycle 14 6 false (-1),
.last 22 (4,false),
.cycle 23 34 true (-1),
.cycle 12 8 false (0),
.cycle 5 15 false (1),
.cycle 18 2 true (-3),
.last 24 (4,false)]))
theorem c4_17_00 : canonicalCheck 89 p4_17_00 6 t4_17_00 = true := by decide +kernel
theorem nr4_17_00 : canonicalResiduals p4_17_00 6 t4_17_00 = [] := by decide +kernel
abbrev p4_17_01 := refine p4_17 (5,false) (some ⟨false,false,1⟩)
def t4_17_01 : PartialAudit := .closed (.split 25 (5,true) (byMove [
.last 28 (4,false),
.cycle 18 42 true (-2),
.cycle 43 1 false (-5),
.last 70 (4,false),
.last 28 (4,false),
.cycle 8 25 false (2),
.cycle 16 50 true (-2),
.cycle 19 34 true (-1),
.last 27 (4,false),
.cycle 17 42 true (-2),
.cycle 18 50 true (-2),
.cycle 20 50 true (-1),
.last 28 (4,false),
.cycle 10 16 false (2),
.cycle 12 14 false (2),
.cycle 5 21 false (2),
.last 28 (4,false),
.cycle 27 10 false (-2),
.last 32 (4,false),
.cycle 19 34 true (-1),
.cycle 23 40 false (1),
.cycle 11 16 false (2),
.cycle 24 2 true (-1),
.cycle 19 42 true (-1)]))
theorem c4_17_01 : canonicalCheck 89 p4_17_01 6 t4_17_01 = true := by decide +kernel
theorem nr4_17_01 : canonicalResiduals p4_17_01 6 t4_17_01 = [] := by decide +kernel
abbrev p4_17_02 := refine p4_17 (5,false) (some ⟨false,false,2⟩)
def t4_17_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c4_17_02 : canonicalCheck 89 p4_17_02 6 t4_17_02 = true := by decide +kernel
theorem nr4_17_02 : canonicalResiduals p4_17_02 6 t4_17_02 = [] := by decide +kernel
abbrev p4_17_03 := refine p4_17 (5,false) (some ⟨false,false,3⟩)
def t4_17_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_17_03 : canonicalCheck 89 p4_17_03 6 t4_17_03 = true := by decide +kernel
theorem nr4_17_03 : canonicalResiduals p4_17_03 6 t4_17_03 = [] := by decide +kernel
abbrev p4_17_04 := refine p4_17 (5,false) (some ⟨false,false,4⟩)
def t4_17_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 27 (5,true),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 23 (5,true),
.cycle 12 5 false (0),
.last 25 (5,true),
.cycle 16 1 false (-2),
.cycle 13 4 true (-3),
.cycle 14 2 true (-3),
.last 25 (5,true),
.cycle 12 5 false (0),
.last 27 (5,true),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 23 (5,true),
.last 19 (5,true),
.last 25 (5,true),
.cycle 8 9 false (1),
.last 18 (5,true),
.cycle 13 4 false (-1)]))
theorem c4_17_04 : canonicalCheck 89 p4_17_04 6 t4_17_04 = true := by decide +kernel
theorem nr4_17_04 : canonicalResiduals p4_17_04 6 t4_17_04 = [] := by decide +kernel
abbrev p4_17_05 := refine p4_17 (5,false) (some ⟨false,false,5⟩)
def t4_17_05 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_17_05 : canonicalCheck 89 p4_17_05 6 t4_17_05 = true := by decide +kernel
theorem nr4_17_05 : canonicalResiduals p4_17_05 6 t4_17_05 = [] := by decide +kernel
abbrev p4_17_06 := refine p4_17 (5,false) (some ⟨false,true,0⟩)
def t4_17_06 : PartialAudit := .closed (.split 25 (5,true) (byMove [
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 1, 524288, 1048576, 32768, 17039360, 16777216, 4096, 8192, 16384, 32768, 18674120, 16777216, 4096, 128, 256, 8, 262144, 16777216, 1, 16777216],[262144, 64, 16777216, 262144, 262144, 1048576, 16777216, 262144, 128, 262144, 16777216, 128, 18674120, 4096, 18674120, 18674120, 18674120, 18674120, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],21757778⟩,
.cycle 18 42 true (-2),
.last 27 (4,false),
.last 40 (4,false),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 1, 524288, 1048576, 32768, 17039360, 16777216, 4096, 8192, 16384, 32768, 17043520, 16777216, 4096, 128, 256, 8, 262144, 16777216, 1, 16777216],[262144, 64, 16777216, 262144, 262144, 16777216, 16777216, 262144, 128, 262144, 16777216, 128, 16781376, 4096, 17309696, 16781376, 16781376, 17309696, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],21757778⟩,
.cycle 58 60 false (4),
.cycle 15 50 true (-2),
.cycle 19 34 true (-1),
.last 27 (4,false),
.cycle 17 42 true (-2),
.cycle 13 58 true (-2),
.cycle 6 50 true (-2),
.cycle 6 20 false (2),
.last 29 (4,false),
.last 27 (4,false),
.cycle 8 18 false (2),
.cycle 6 22 false (2),
.cycle 6 22 false (2),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 1, 524288, 1048576, 32768, 17039360, 16777216, 4096, 8192, 16384, 32768, 17043520, 16777216, 4096, 128, 256, 8, 262144, 16777216, 1, 16777216],[262144, 64, 16777216, 262144, 262144, 64, 16777216, 262144, 128, 262144, 16777216, 262144, 16781376, 4096, 17309696, 16781376, 16781376, 4096, 262144, 64, 16777216, 16777216, 262144, 64, 16777216],21757778⟩,
.cycle 19 34 true (-1),
.cycle 11 59 false (3),
.last 29 (4,false),
.cycle 24 2 true (-1),
.cycle 20 50 true (-1)]))
theorem c4_17_06 : canonicalCheck 89 p4_17_06 6 t4_17_06 = true := by decide +kernel
theorem nr4_17_06 : canonicalResiduals p4_17_06 6 t4_17_06 = [] := by decide +kernel
abbrev p4_17_07 := refine p4_17 (5,false) (some ⟨false,true,1⟩)
def t4_17_07 : PartialAudit := .closed (.split 21 (5,true) (byMove [
.cycle 19 5 false (1),
.cycle 25 42 true (-1),
.cycle 23 1 false (-1),
.cycle 22 1 false (-2),
.last 22 (4,false),
.proven BB6.Agent19Raw40.A1LC1RACompact.M13.table BB6.Agent19Raw40.A1LC1RACompact.M13.never,
.cycle 15 50 true (-1),
.cycle 15 34 true (-1),
.last 23 (4,false),
.cycle 15 42 true (-1),
.cycle 13 42 true (-2),
.last 27 (4,false),
.last 39 (4,false),
.last 76 (4,false),
.last 78 (4,false),
.cycle 22 1 false (-2),
.last 22 (4,false),
.last 26 (4,false),
.last 24 (4,false),
.cycle 15 34 true (-1),
.last 72 (4,false),
.last 88 (4,false),
.cycle 20 2 true (-1),
.last 27 (4,false)]))
theorem c4_17_07 : canonicalCheck 89 p4_17_07 6 t4_17_07 = true := by decide +kernel
theorem nr4_17_07 : canonicalResiduals p4_17_07 6 t4_17_07 = [] := by decide +kernel
abbrev p4_17_08 := refine p4_17 (5,false) (some ⟨false,true,2⟩)
def t4_17_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 0 17 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 19 1 false (-1),
.last 21 (5,true),
.last 25 (5,true),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.cycle 32 1 true (2),
.cycle 7 50 true (-2),
.last 23 (5,true),
.cycle 12 6 false (0),
.last 25 (5,true),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 14 3 false (-1),
.last 21 (5,true),
.last 25 (5,true),
.cycle 8 12 false (1),
.cycle 8 10 false (1),
.last 20 (5,true),
.cycle 7 50 true (-2)]))
theorem c4_17_08 : canonicalCheck 89 p4_17_08 6 t4_17_08 = true := by decide +kernel
theorem nr4_17_08 : canonicalResiduals p4_17_08 6 t4_17_08 = [] := by decide +kernel
abbrev p4_17_09 := refine p4_17 (5,false) (some ⟨false,true,3⟩)
def t4_17_09 : PartialAudit := .closed (.split 23 (5,true) (byMove [
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 8, 524288, 1048576, 32768, 17039360, 16777216, 32768, 8192, 16384, 32768, 18674120, 16777216, 32768, 128, 256, 8, 262144, 16777216, 8, 16777216],[262144, 64, 16777216, 262144, 262144, 1048576, 16777216, 262144, 128, 262144, 16777216, 128, 18674120, 4096, 18674120, 18674120, 18674120, 18674120, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],21757778⟩,
.cycle 16 42 true (-2),
.last 25 (4,false),
.last 38 (4,false),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 8, 524288, 1048576, 32768, 17039360, 16777216, 32768, 8192, 16384, 32768, 17043520, 16777216, 32768, 128, 256, 8, 262144, 16777216, 8, 16777216],[262144, 64, 16777216, 262144, 262144, 16777216, 16777216, 262144, 128, 262144, 16777216, 128, 16781376, 4096, 17309696, 16781376, 16781376, 17309696, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],21757778⟩,
.cycle 26 1 false (-2),
.cycle 15 50 true (-2),
.cycle 17 34 true (-1),
.last 25 (4,false),
.cycle 15 42 true (-2),
.cycle 13 50 true (-2),
.cycle 8 42 true (-2),
.cycle 6 18 false (2),
.last 27 (4,false),
.last 25 (4,false),
.cycle 8 16 false (2),
.cycle 8 18 false (2),
.cycle 8 18 false (2),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 8, 524288, 1048576, 32768, 17039360, 16777216, 32768, 8192, 16384, 32768, 17043520, 16777216, 32768, 128, 256, 8, 262144, 16777216, 8, 16777216],[262144, 64, 16777216, 262144, 262144, 64, 16777216, 262144, 128, 262144, 16777216, 262144, 16781376, 4096, 17309696, 16781376, 16781376, 4096, 262144, 64, 16777216, 16777216, 262144, 64, 16777216],21757778⟩,
.cycle 17 34 true (-1),
.cycle 11 53 false (3),
.last 27 (4,false),
.cycle 22 2 true (-1),
.cycle 18 42 true (-1)]))
theorem c4_17_09 : canonicalCheck 89 p4_17_09 6 t4_17_09 = true := by decide +kernel
theorem nr4_17_09 : canonicalResiduals p4_17_09 6 t4_17_09 = [] := by decide +kernel
abbrev p4_17_10 := refine p4_17 (5,false) (some ⟨false,true,4⟩)
def t4_17_10 : PartialAudit := .closed (.cycle 13 2 true (-2))
theorem c4_17_10 : canonicalCheck 89 p4_17_10 6 t4_17_10 = true := by decide +kernel
theorem nr4_17_10 : canonicalResiduals p4_17_10 6 t4_17_10 = [] := by decide +kernel
abbrev p4_17_11 := refine p4_17 (5,false) (some ⟨false,true,5⟩)
def t4_17_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 32, 524288, 1048576, 32768, 17039360, 16777216, 131072, 8192, 16384, 32768, 18674120, 16777216, 131072, 128, 256, 8, 262144, 16777216, 32, 16777216],[262144, 64, 16777216, 262144, 1048576, 1048576, 16777216, 262144, 136, 262144, 16777216, 128, 18674120, 4096, 18674120, 18674120, 18674120, 18674120, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],21624658⟩,
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 26 1 true (2),
.cycle 9 34 true (-2),
.cycle 17 22 true (-1),
.cycle 7 42 true (-2),
.cycle 16 1 false (0),
.last 16 (4,false),
.cycle 20 1 true (4),
.cycle 6 18 false (2),
.cycle 12 5 false (0),
.last 27 (4,false),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 14 2 true (-2),
.last 24 (4,false),
.cycle 17 34 true (-1),
.cycle 8 23 false (2),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 20 1 true (4)]))
theorem c4_17_11 : canonicalCheck 89 p4_17_11 6 t4_17_11 = true := by decide +kernel
theorem nr4_17_11 : canonicalResiduals p4_17_11 6 t4_17_11 = [] := by decide +kernel
abbrev p4_17_12 := refine p4_17 (5,false) (some ⟨true,false,0⟩)
def t4_17_12 : PartialAudit := .closed (.cycle 9 6 false (1))
theorem c4_17_12 : canonicalCheck 89 p4_17_12 6 t4_17_12 = true := by decide +kernel
theorem nr4_17_12 : canonicalResiduals p4_17_12 6 t4_17_12 = [] := by decide +kernel
abbrev p4_17_13 := refine p4_17 (5,false) (some ⟨true,false,1⟩)
def t4_17_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c4_17_13 : canonicalCheck 89 p4_17_13 6 t4_17_13 = true := by decide +kernel
theorem nr4_17_13 : canonicalResiduals p4_17_13 6 t4_17_13 = [] := by decide +kernel
abbrev p4_17_14 := refine p4_17 (5,false) (some ⟨true,false,2⟩)
def t4_17_14 : PartialAudit := .closed (.cycle 7 8 false (1))
theorem c4_17_14 : canonicalCheck 89 p4_17_14 6 t4_17_14 = true := by decide +kernel
theorem nr4_17_14 : canonicalResiduals p4_17_14 6 t4_17_14 = [] := by decide +kernel
abbrev p4_17_15 := refine p4_17 (5,false) (some ⟨true,false,3⟩)
def t4_17_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_17_15 : canonicalCheck 89 p4_17_15 6 t4_17_15 = true := by decide +kernel
theorem nr4_17_15 : canonicalResiduals p4_17_15 6 t4_17_15 = [] := by decide +kernel
abbrev p4_17_16 := refine p4_17 (5,false) (some ⟨true,false,4⟩)
def t4_17_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 20 (5,true),
.last 24 (5,true),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.cycle 6 10 false (1),
.cycle 12 9 false (0),
.last 27 (5,true),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 24 (5,true),
.cycle 10 6 false (1),
.cycle 12 4 false (0),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c4_17_16 : canonicalCheck 89 p4_17_16 6 t4_17_16 = true := by decide +kernel
theorem nr4_17_16 : canonicalResiduals p4_17_16 6 t4_17_16 = [] := by decide +kernel
abbrev p4_17_17 := refine p4_17 (5,false) (some ⟨true,false,5⟩)
def t4_17_17 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_17_17 : canonicalCheck 89 p4_17_17 6 t4_17_17 = true := by decide +kernel
theorem nr4_17_17 : canonicalResiduals p4_17_17 6 t4_17_17 = [] := by decide +kernel
abbrev p4_17_18 := refine p4_17 (5,false) (some ⟨true,true,0⟩)
def t4_17_18 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.last 29 (5,true),
.cycle 8 14 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.last 23 (5,true),
.last 25 (5,true),
.cycle 12 7 false (0),
.last 27 (5,true),
.cycle 18 1 false (-2),
.cycle 13 6 true (-3),
.cycle 14 4 true (-3),
.last 27 (5,true),
.cycle 12 7 false (0),
.last 29 (5,true),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 14 4 false (-1),
.last 25 (5,true),
.last 21 (5,true),
.last 27 (5,true),
.cycle 8 11 false (1),
.last 20 (5,true),
.cycle 11 8 false (1)]))
theorem c4_17_18 : canonicalCheck 89 p4_17_18 6 t4_17_18 = true := by decide +kernel
theorem nr4_17_18 : canonicalResiduals p4_17_18 6 t4_17_18 = [] := by decide +kernel
abbrev p4_17_19 := refine p4_17 (5,false) (some ⟨true,true,1⟩)
def t4_17_19 : PartialAudit := .closed (.split 21 (5,true) (byMove [
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 128, 524288, 1048576, 32768, 17039360, 16777216, 524288, 8192, 16384, 32768, 18674120, 16777216, 8192, 128, 256, 8, 262144, 16777216, 128, 16777216],[262144, 64, 16777216, 262144, 262144, 1048576, 16777216, 262144, 128, 262144, 16777216, 128, 18674120, 4096, 18674120, 18674120, 18674120, 18674120, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],21757778⟩,
.cycle 15 42 true (-2),
.last 23 (4,false),
.last 36 (4,false),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 128, 524288, 1048576, 32768, 17039360, 16777216, 524288, 8192, 16384, 32768, 17043520, 16777216, 8192, 128, 256, 8, 262144, 16777216, 128, 16777216],[262144, 64, 16777216, 262144, 262144, 16777216, 16777216, 262144, 128, 262144, 16777216, 128, 16781376, 4096, 17309696, 16781376, 16781376, 17309696, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],21757778⟩,
.cycle 1 38 false (3),
.cycle 15 50 true (-1),
.cycle 15 34 true (-1),
.last 23 (4,false),
.cycle 15 42 true (-1),
.cycle 13 42 true (-2),
.cycle 10 34 true (-2),
.cycle 6 16 false (2),
.last 25 (4,false),
.last 23 (4,false),
.cycle 8 14 false (2),
.cycle 10 14 false (2),
.cycle 10 14 false (2),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 128, 524288, 1048576, 32768, 17039360, 16777216, 524288, 8192, 16384, 32768, 17043520, 16777216, 8192, 128, 256, 8, 262144, 16777216, 128, 16777216],[262144, 64, 16777216, 262144, 262144, 64, 16777216, 262144, 128, 262144, 16777216, 262144, 16781376, 4096, 17309696, 16781376, 16781376, 4096, 262144, 64, 16777216, 16777216, 262144, 64, 16777216],21757778⟩,
.cycle 15 34 true (-1),
.cycle 11 47 false (3),
.last 25 (4,false),
.cycle 20 2 true (-1),
.cycle 17 34 true (-1)]))
theorem c4_17_19 : canonicalCheck 89 p4_17_19 6 t4_17_19 = true := by decide +kernel
theorem nr4_17_19 : canonicalResiduals p4_17_19 6 t4_17_19 = [] := by decide +kernel
abbrev p4_17_20 := refine p4_17 (5,false) (some ⟨true,true,2⟩)
def t4_17_20 : PartialAudit := .closed (.cycle 12 3 false (0))
theorem c4_17_20 : canonicalCheck 89 p4_17_20 6 t4_17_20 = true := by decide +kernel
theorem nr4_17_20 : canonicalResiduals p4_17_20 6 t4_17_20 = [] := by decide +kernel
abbrev p4_17_21 := refine p4_17 (5,false) (some ⟨true,true,3⟩)
def t4_17_21 : PartialAudit := .closed (.cycle 5 10 false (1))
theorem c4_17_21 : canonicalCheck 89 p4_17_21 6 t4_17_21 = true := by decide +kernel
theorem nr4_17_21 : canonicalResiduals p4_17_21 6 t4_17_21 = [] := by decide +kernel
abbrev p4_17_22 := refine p4_17 (5,false) (some ⟨true,true,4⟩)
def t4_17_22 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.cycle 15 5 false (-1),
.cycle 20 42 true (-2),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.last 18 (4,false),
.cycle 15 50 true (-2),
.cycle 15 34 true (-2),
.last 18 (4,false),
.cycle 15 42 true (-2),
.cycle 13 4 true (-2),
.last 25 (4,false),
.cycle 9 8 false (1),
.cycle 12 6 false (0),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 14 3 false (-1),
.last 19 (4,false),
.cycle 15 34 true (-2),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.cycle 15 2 true (-2),
.last 25 (4,false)]))
theorem c4_17_22 : canonicalCheck 89 p4_17_22 6 t4_17_22 = true := by decide +kernel
theorem nr4_17_22 : canonicalResiduals p4_17_22 6 t4_17_22 = [] := by decide +kernel
abbrev p4_17_23 := refine p4_17 (5,false) (some ⟨true,true,5⟩)
def t4_17_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 28 (4,false),
.cycle 19 42 true (-2),
.last 17 (4,false),
.cycle 5 19 false (1),
.cycle 13 3 false (-1),
.cycle 56 1 true (-6),
.cycle 9 34 true (-2),
.cycle 36 34 true (1),
.cycle 7 42 true (-2),
.cycle 8 10 false (1),
.last 16 (4,false),
.cycle 20 1 true (4),
.cycle 6 10 false (1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.cycle 14 3 false (-1),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 2048, 524288, 1048576, 32768, 17039360, 16777216, 8388608, 8192, 16384, 32768, 17043520, 16777216, 131072, 128, 256, 8, 262144, 16777216, 2048, 16777216],[262144, 64, 16777216, 262144, 262144, 64, 16777216, 262144, 128, 262144, 16777216, 262144, 16781376, 4096, 17309696, 16781376, 16781376, 4096, 262144, 64, 16777216, 16777216, 262144, 64, 16777216],21624658⟩,
.cycle 17 34 true (-1),
.cycle 2 29 false (3),
.cycle 4 12 false (2),
.last 16 (4,false),
.cycle 20 1 true (4)]))
theorem c4_17_23 : canonicalCheck 89 p4_17_23 6 t4_17_23 = true := by decide +kernel
theorem nr4_17_23 : canonicalResiduals p4_17_23 6 t4_17_23 = [] := by decide +kernel
def k4_17 : Move → PartialAudit := byPartialMove [t4_17_00,t4_17_01,t4_17_02,t4_17_03,t4_17_04,t4_17_05,t4_17_06,t4_17_07,t4_17_08,t4_17_09,t4_17_10,t4_17_11,t4_17_12,t4_17_13,t4_17_14,t4_17_15,t4_17_16,t4_17_17,t4_17_18,t4_17_19,t4_17_20,t4_17_21,t4_17_22,t4_17_23]
def t4_17 : PartialAudit := .split 14 (5,false) k4_17
theorem q4_17 : zipQueryOK 89 p4_17 14 (5,false) = true := by decide
theorem ck4_17 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p4_17 (5,false) (some m)) (max 6 (m.next.val+1)) (k4_17 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_17_00
  · exact c4_17_06
  · exact c4_17_12
  · exact c4_17_18
  · exact c4_17_01
  · exact c4_17_07
  · exact c4_17_13
  · exact c4_17_19
  · exact c4_17_02
  · exact c4_17_08
  · exact c4_17_14
  · exact c4_17_20
  · exact c4_17_03
  · exact c4_17_09
  · exact c4_17_15
  · exact c4_17_21
  · exact c4_17_04
  · exact c4_17_10
  · exact c4_17_16
  · exact c4_17_22
  · exact c4_17_05
  · exact c4_17_11
  · exact c4_17_17
  · exact c4_17_23
theorem c4_17 : canonicalCheck 89 p4_17 6 t4_17 = true := by
  simp only [t4_17,canonicalCheck,q4_17,Bool.true_and]
  exact allMoves_of _ ck4_17
theorem nr4_17 : canonicalResiduals p4_17 6 t4_17 = [] := by
  unfold t4_17
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_17_00
  · exact nr4_17_06
  · exact nr4_17_12
  · exact nr4_17_18
  · exact nr4_17_01
  · exact nr4_17_07
  · exact nr4_17_13
  · exact nr4_17_19
  · exact nr4_17_02
  · exact nr4_17_08
  · exact nr4_17_14
  · exact nr4_17_20
  · exact nr4_17_03
  · exact nr4_17_09
  · exact nr4_17_15
  · exact nr4_17_21
  · exact nr4_17_04
  · exact nr4_17_10
  · exact nr4_17_16
  · exact nr4_17_22
  · exact nr4_17_05
  · exact nr4_17_11
  · exact nr4_17_17
  · exact nr4_17_23
abbrev p4_18 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,true,0⟩)
def t4_18 : PartialAudit := .closed (.cycle 9 26 true (-1))
theorem c4_18 : canonicalCheck 89 p4_18 5 t4_18 = true := by decide +kernel
theorem nr4_18 : canonicalResiduals p4_18 5 t4_18 = [] := by decide +kernel
abbrev p4_19 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,true,1⟩)
def t4_19 : PartialAudit := .closed (.cycle 12 20 true (-1))
theorem c4_19 : canonicalCheck 89 p4_19 5 t4_19 = true := by decide +kernel
theorem nr4_19 : canonicalResiduals p4_19 5 t4_19 = [] := by decide +kernel
abbrev p4_20 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,true,2⟩)
def t4_20 : PartialAudit := .closed (.cycle 7 34 true (-1))
theorem c4_20 : canonicalCheck 89 p4_20 5 t4_20 = true := by decide +kernel
theorem nr4_20 : canonicalResiduals p4_20 5 t4_20 = [] := by decide +kernel
abbrev p4_21 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,true,3⟩)
def t4_21 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c4_21 : canonicalCheck 89 p4_21 5 t4_21 = true := by decide +kernel
theorem nr4_21 : canonicalResiduals p4_21 5 t4_21 = [] := by decide +kernel
abbrev p4_22 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,true,4⟩)
abbrev p4_22_00 := refine p4_22 (4,false) (some ⟨false,false,0⟩)
def t4_22_00 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 15, 64, 64],[15, 1, 15, 15, 16, 64, 64],96⟩)
theorem c4_22_00 : canonicalCheck 89 p4_22_00 5 t4_22_00 = true := by decide +kernel
theorem nr4_22_00 : canonicalResiduals p4_22_00 5 t4_22_00 = [] := by decide +kernel
abbrev p4_22_01 := refine p4_22 (4,false) (some ⟨false,false,1⟩)
def t4_22_01 : PartialAudit := .closed (.cycle 9 34 true (-1))
theorem c4_22_01 : canonicalCheck 89 p4_22_01 5 t4_22_01 = true := by decide +kernel
theorem nr4_22_01 : canonicalResiduals p4_22_01 5 t4_22_01 = [] := by decide +kernel
abbrev p4_22_02 := refine p4_22 (4,false) (some ⟨false,false,2⟩)
def t4_22_02 : PartialAudit := .closed (.cycle 18 1 false (-2))
theorem c4_22_02 : canonicalCheck 89 p4_22_02 5 t4_22_02 = true := by decide +kernel
theorem nr4_22_02 : canonicalResiduals p4_22_02 5 t4_22_02 = [] := by decide +kernel
abbrev p4_22_03 := refine p4_22 (4,false) (some ⟨false,false,3⟩)
def t4_22_03 : PartialAudit := .closed (.cycle 28 1 false (-4))
theorem c4_22_03 : canonicalCheck 89 p4_22_03 5 t4_22_03 = true := by decide +kernel
theorem nr4_22_03 : canonicalResiduals p4_22_03 5 t4_22_03 = [] := by decide +kernel
abbrev p4_22_04 := refine p4_22 (4,false) (some ⟨false,false,4⟩)
def t4_22_04 : PartialAudit := .closed (.cycle 13 2 true (-1))
theorem c4_22_04 : canonicalCheck 89 p4_22_04 5 t4_22_04 = true := by decide +kernel
theorem nr4_22_04 : canonicalResiduals p4_22_04 5 t4_22_04 = [] := by decide +kernel
abbrev p4_22_05 := refine p4_22 (4,false) (some ⟨false,false,5⟩)
def t4_22_05 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 30 (5,false),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 9 34 true (-1),
.cycle 17 22 true (0),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 17 (5,false),
.last 16 (5,false),
.last 28 (5,false),
.cycle 12 5 false (0),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 16777216, 524288, 1048576, 32768, 17039360, 128, 16777216, 8192, 16384, 32768, 18674120, 18674120, 16777216, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 16777216, 262144, 1024, 262144, 16777216, 262144, 128, 262144, 4194304, 16777216, 18674120, 4096, 18674120, 18674120, 65536, 18674120, 262144, 64, 16777216, 16777216, 1024, 262144, 16777216],30145394⟩,
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 9 34 true (-1),
.cycle 12 30 true (-1),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.cycle 14 2 true (-1),
.last 16 (5,false)]))
theorem c4_22_05 : canonicalCheck 89 p4_22_05 6 t4_22_05 = true := by decide +kernel
theorem nr4_22_05 : canonicalResiduals p4_22_05 6 t4_22_05 = [] := by decide +kernel
abbrev p4_22_06 := refine p4_22 (4,false) (some ⟨false,true,0⟩)
def t4_22_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c4_22_06 : canonicalCheck 89 p4_22_06 5 t4_22_06 = true := by decide +kernel
theorem nr4_22_06 : canonicalResiduals p4_22_06 5 t4_22_06 = [] := by decide +kernel
abbrev p4_22_07 := refine p4_22 (4,false) (some ⟨false,true,1⟩)
def t4_22_07 : PartialAudit := .closed (.cycle 12 22 true (-1))
theorem c4_22_07 : canonicalCheck 89 p4_22_07 5 t4_22_07 = true := by decide +kernel
theorem nr4_22_07 : canonicalResiduals p4_22_07 5 t4_22_07 = [] := by decide +kernel
abbrev p4_22_08 := refine p4_22 (4,false) (some ⟨false,true,2⟩)
def t4_22_08 : PartialAudit := .closed (.cycle 8 23 true (-1))
theorem c4_22_08 : canonicalCheck 89 p4_22_08 5 t4_22_08 = true := by decide +kernel
theorem nr4_22_08 : canonicalResiduals p4_22_08 5 t4_22_08 = [] := by decide +kernel
abbrev p4_22_09 := refine p4_22 (4,false) (some ⟨false,true,3⟩)
def t4_22_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c4_22_09 : canonicalCheck 89 p4_22_09 5 t4_22_09 = true := by decide +kernel
theorem nr4_22_09 : canonicalResiduals p4_22_09 5 t4_22_09 = [] := by decide +kernel
abbrev p4_22_10 := refine p4_22 (4,false) (some ⟨false,true,4⟩)
def t4_22_10 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c4_22_10 : canonicalCheck 89 p4_22_10 5 t4_22_10 = true := by decide +kernel
theorem nr4_22_10 : canonicalResiduals p4_22_10 5 t4_22_10 = [] := by decide +kernel
abbrev p4_22_11 := refine p4_22 (4,false) (some ⟨false,true,5⟩)
def t4_22_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 44 (5,false),
.cycle 26 26 true (-1),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 17 (5,false),
.last 16 (5,false),
.cycle 0 26 true (-1),
.last 20 (5,false),
.last 18 (5,false),
.cycle 8 19 true (-1),
.last 19 (5,false),
.last 18 (5,false),
.cycle 9 34 true (-1),
.last 30 (5,false),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.cycle 14 2 true (0),
.last 16 (5,false),
.last 19 (5,false),
.cycle 1 21 true (-1),
.last 34 (5,false),
.cycle 30 9 true (1),
.last 19 (5,false),
.last 18 (5,false)]))
theorem c4_22_11 : canonicalCheck 89 p4_22_11 6 t4_22_11 = true := by decide +kernel
theorem nr4_22_11 : canonicalResiduals p4_22_11 6 t4_22_11 = [] := by decide +kernel
abbrev p4_22_12 := refine p4_22 (4,false) (some ⟨true,false,0⟩)
def t4_22_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c4_22_12 : canonicalCheck 89 p4_22_12 5 t4_22_12 = true := by decide +kernel
theorem nr4_22_12 : canonicalResiduals p4_22_12 5 t4_22_12 = [] := by decide +kernel
abbrev p4_22_13 := refine p4_22 (4,false) (some ⟨true,false,1⟩)
def t4_22_13 : PartialAudit := .closed (.cycle 12 8 false (0))
theorem c4_22_13 : canonicalCheck 89 p4_22_13 5 t4_22_13 = true := by decide +kernel
theorem nr4_22_13 : canonicalResiduals p4_22_13 5 t4_22_13 = [] := by decide +kernel
abbrev p4_22_14 := refine p4_22 (4,false) (some ⟨true,false,2⟩)
def t4_22_14 : PartialAudit := .closed (.cycle 12 18 false (1))
theorem c4_22_14 : canonicalCheck 89 p4_22_14 5 t4_22_14 = true := by decide +kernel
theorem nr4_22_14 : canonicalResiduals p4_22_14 5 t4_22_14 = [] := by decide +kernel
abbrev p4_22_15 := refine p4_22 (4,false) (some ⟨true,false,3⟩)
def t4_22_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c4_22_15 : canonicalCheck 89 p4_22_15 5 t4_22_15 = true := by decide +kernel
theorem nr4_22_15 : canonicalResiduals p4_22_15 5 t4_22_15 = [] := by decide +kernel
abbrev p4_22_16 := refine p4_22 (4,false) (some ⟨true,false,4⟩)
def t4_22_16 : PartialAudit := .closed (.cycle 18 3 true (2))
theorem c4_22_16 : canonicalCheck 89 p4_22_16 5 t4_22_16 = true := by decide +kernel
theorem nr4_22_16 : canonicalResiduals p4_22_16 5 t4_22_16 = [] := by decide +kernel
abbrev p4_22_17 := refine p4_22 (4,false) (some ⟨true,false,5⟩)
def t4_22_17 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 37 (5,false),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 6 10 true (-1),
.last 20 (5,false),
.last 18 (5,false),
.cycle 8 8 true (-1),
.cycle 19 3 true (3),
.last 20 (5,false),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.last 19 (5,false),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.cycle 19 3 true (3),
.last 20 (5,false)]))
theorem c4_22_17 : canonicalCheck 89 p4_22_17 6 t4_22_17 = true := by decide +kernel
theorem nr4_22_17 : canonicalResiduals p4_22_17 6 t4_22_17 = [] := by decide +kernel
abbrev p4_22_18 := refine p4_22 (4,false) (some ⟨true,true,0⟩)
def t4_22_18 : PartialAudit := .closed (.cycle 11 4 true (-1))
theorem c4_22_18 : canonicalCheck 89 p4_22_18 5 t4_22_18 = true := by decide +kernel
theorem nr4_22_18 : canonicalResiduals p4_22_18 5 t4_22_18 = [] := by decide +kernel
abbrev p4_22_19 := refine p4_22 (4,false) (some ⟨true,true,1⟩)
def t4_22_19 : PartialAudit := .closed (.cycle 10 26 true (-1))
theorem c4_22_19 : canonicalCheck 89 p4_22_19 5 t4_22_19 = true := by decide +kernel
theorem nr4_22_19 : canonicalResiduals p4_22_19 5 t4_22_19 = [] := by decide +kernel
abbrev p4_22_20 := refine p4_22 (4,false) (some ⟨true,true,2⟩)
def t4_22_20 : PartialAudit := .closed (.cycle 12 20 true (-1))
theorem c4_22_20 : canonicalCheck 89 p4_22_20 5 t4_22_20 = true := by decide +kernel
theorem nr4_22_20 : canonicalResiduals p4_22_20 5 t4_22_20 = [] := by decide +kernel
abbrev p4_22_21 := refine p4_22 (4,false) (some ⟨true,true,3⟩)
def t4_22_21 : PartialAudit := .closed (.cycle 8 12 false (1))
theorem c4_22_21 : canonicalCheck 89 p4_22_21 5 t4_22_21 = true := by decide +kernel
theorem nr4_22_21 : canonicalResiduals p4_22_21 5 t4_22_21 = [] := by decide +kernel
abbrev p4_22_22 := refine p4_22 (4,false) (some ⟨true,true,4⟩)
def t4_22_22 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c4_22_22 : canonicalCheck 89 p4_22_22 5 t4_22_22 = true := by decide +kernel
theorem nr4_22_22 : canonicalResiduals p4_22_22 5 t4_22_22 = [] := by decide +kernel
abbrev p4_22_23 := refine p4_22 (4,false) (some ⟨true,true,5⟩)
def t4_22_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 19 (5,false),
.cycle 24 22 true (1),
.last 19 (5,false),
.cycle 5 11 false (1),
.last 24 (5,false),
.last 18 (5,false),
.cycle 0 26 true (-1),
.last 20 (5,false),
.last 18 (5,false),
.cycle 24 22 true (-1),
.last 19 (5,false),
.last 18 (5,false),
.last 19 (5,false),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.last 21 (5,false),
.last 18 (5,false),
.cycle 11 26 true (-1),
.cycle 22 18 true (1),
.last 36 (5,false),
.cycle 11 6 true (-1),
.last 19 (5,false),
.last 18 (5,false)]))
theorem c4_22_23 : canonicalCheck 89 p4_22_23 6 t4_22_23 = true := by decide +kernel
theorem nr4_22_23 : canonicalResiduals p4_22_23 6 t4_22_23 = [] := by decide +kernel
def k4_22 : Move → PartialAudit := byPartialMove [t4_22_00,t4_22_01,t4_22_02,t4_22_03,t4_22_04,t4_22_05,t4_22_06,t4_22_07,t4_22_08,t4_22_09,t4_22_10,t4_22_11,t4_22_12,t4_22_13,t4_22_14,t4_22_15,t4_22_16,t4_22_17,t4_22_18,t4_22_19,t4_22_20,t4_22_21,t4_22_22,t4_22_23]
def t4_22 : PartialAudit := .split 14 (4,false) k4_22
theorem q4_22 : zipQueryOK 89 p4_22 14 (4,false) = true := by decide
theorem ck4_22 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p4_22 (4,false) (some m)) (max 5 (m.next.val+1)) (k4_22 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_22_00
  · exact c4_22_06
  · exact c4_22_12
  · exact c4_22_18
  · exact c4_22_01
  · exact c4_22_07
  · exact c4_22_13
  · exact c4_22_19
  · exact c4_22_02
  · exact c4_22_08
  · exact c4_22_14
  · exact c4_22_20
  · exact c4_22_03
  · exact c4_22_09
  · exact c4_22_15
  · exact c4_22_21
  · exact c4_22_04
  · exact c4_22_10
  · exact c4_22_16
  · exact c4_22_22
  · exact c4_22_05
  · exact c4_22_11
  · exact c4_22_17
  · exact c4_22_23
theorem c4_22 : canonicalCheck 89 p4_22 5 t4_22 = true := by
  simp only [t4_22,canonicalCheck,q4_22,Bool.true_and]
  exact allMoves_of _ ck4_22
theorem nr4_22 : canonicalResiduals p4_22 5 t4_22 = [] := by
  unfold t4_22
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_22_00
  · exact nr4_22_06
  · exact nr4_22_12
  · exact nr4_22_18
  · exact nr4_22_01
  · exact nr4_22_07
  · exact nr4_22_13
  · exact nr4_22_19
  · exact nr4_22_02
  · exact nr4_22_08
  · exact nr4_22_14
  · exact nr4_22_20
  · exact nr4_22_03
  · exact nr4_22_09
  · exact nr4_22_15
  · exact nr4_22_21
  · exact nr4_22_04
  · exact nr4_22_10
  · exact nr4_22_16
  · exact nr4_22_22
  · exact nr4_22_05
  · exact nr4_22_11
  · exact nr4_22_17
  · exact nr4_22_23
end BB6.Agent19Raw40.Raw40C1LC1RA
