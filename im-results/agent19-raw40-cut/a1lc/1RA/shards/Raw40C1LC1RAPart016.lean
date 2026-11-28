import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p16_11 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,true,5⟩)
abbrev p16_11_00 := refine p16_11 (5,true) (some ⟨false,false,0⟩)
def t16_11_00 : PartialAudit := .closed (.cycle 12 30 true (-1))
theorem c16_11_00 : canonicalCheck 89 p16_11_00 6 t16_11_00 = true := by decide +kernel
theorem nr16_11_00 : canonicalResiduals p16_11_00 6 t16_11_00 = [] := by decide +kernel
abbrev p16_11_01 := refine p16_11 (5,true) (some ⟨false,false,1⟩)
def t16_11_01 : PartialAudit := .closed (.cycle 7 42 true (-1))
theorem c16_11_01 : canonicalCheck 89 p16_11_01 6 t16_11_01 = true := by decide +kernel
theorem nr16_11_01 : canonicalResiduals p16_11_01 6 t16_11_01 = [] := by decide +kernel
abbrev p16_11_02 := refine p16_11 (5,true) (some ⟨false,false,2⟩)
def t16_11_02 : PartialAudit := .closed (.cycle 16 1 false (0))
theorem c16_11_02 : canonicalCheck 89 p16_11_02 6 t16_11_02 = true := by decide +kernel
theorem nr16_11_02 : canonicalResiduals p16_11_02 6 t16_11_02 = [] := by decide +kernel
abbrev p16_11_03 := refine p16_11 (5,true) (some ⟨false,false,3⟩)
def t16_11_03 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c16_11_03 : canonicalCheck 89 p16_11_03 6 t16_11_03 = true := by decide +kernel
theorem nr16_11_03 : canonicalResiduals p16_11_03 6 t16_11_03 = [] := by decide +kernel
abbrev p16_11_04 := refine p16_11 (5,true) (some ⟨false,false,4⟩)
def t16_11_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 22 42 false (2),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.last 16 (5,false),
.cycle 9 34 true (-1),
.cycle 17 22 true (0),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 22 (5,false),
.last 16 (5,false),
.cycle 9 19 false (2),
.cycle 12 5 false (0),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 64, 64, 4096, 128, 256, 8, 64, 64, 4096, 4096],[64, 64, 64, 64, 32, 128, 64, 64, 128, 64, 32, 4096, 4096],6176⟩,
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.last 16 (5,false),
.cycle 9 34 true (-1),
.cycle 12 30 true (-1),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 22 (5,false),
.last 16 (5,false)]))
theorem c16_11_04 : canonicalCheck 89 p16_11_04 6 t16_11_04 = true := by decide +kernel
theorem nr16_11_04 : canonicalResiduals p16_11_04 6 t16_11_04 = [] := by decide +kernel
abbrev p16_11_05 := refine p16_11 (5,true) (some ⟨false,false,5⟩)
def t16_11_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.last 29 (4,false),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 15 1 false (-1),
.cycle 9 34 true (-1),
.cycle 17 22 true (0),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 16 (4,false),
.cycle 24 1 true (2),
.last 27 (4,false),
.cycle 12 5 false (0),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 262144, 524288, 1048576, 32768, 18674120, 16777216, 18674120, 8192, 16384, 32768, 18674120, 16777216, 18674120, 128, 256, 8, 262144, 16777216, 262144, 16777216],[262144, 64, 16777216, 262144, 32, 128, 18674120, 262144, 128, 262144, 131072, 1310720, 18674120, 4096, 18674120, 18674120, 131072, 18674120, 262144, 64, 18674120, 18674120, 32, 136, 16777216],21757778⟩,
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 15 1 false (-1),
.cycle 9 34 true (-1),
.cycle 12 30 true (-1),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 42 1 true (-4)]))
theorem c16_11_05 : canonicalCheck 89 p16_11_05 6 t16_11_05 = true := by decide +kernel
theorem nr16_11_05 : canonicalResiduals p16_11_05 6 t16_11_05 = [] := by decide +kernel
abbrev p16_11_06 := refine p16_11 (5,true) (some ⟨false,true,0⟩)
def t16_11_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c16_11_06 : canonicalCheck 89 p16_11_06 6 t16_11_06 = true := by decide +kernel
theorem nr16_11_06 : canonicalResiduals p16_11_06 6 t16_11_06 = [] := by decide +kernel
abbrev p16_11_07 := refine p16_11 (5,true) (some ⟨false,true,1⟩)
def t16_11_07 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.cycle 12 42 true (-1),
.cycle 7 58 true (-1),
.cycle 20 1 false (0),
.cycle 19 1 false (-1),
.cycle 18 1 false (0),
.last 19 (5,false),
.cycle 6 58 true (-1),
.cycle 15 4 true (0),
.cycle 17 2 true (0),
.cycle 8 50 true (-1),
.cycle 13 18 true (-1),
.cycle 14 26 true (0),
.cycle 9 10 true (-1),
.cycle 12 8 true (-1),
.cycle 7 12 true (-1),
.cycle 19 1 false (-1),
.cycle 18 1 false (0),
.last 19 (5,false),
.cycle 16 3 false (2),
.cycle 10 42 true (-1),
.cycle 12 34 true (-1),
.cycle 5 14 true (-1),
.cycle 13 18 true (-1),
.cycle 14 26 true (0)]))
theorem c16_11_07 : canonicalCheck 89 p16_11_07 6 t16_11_07 = true := by decide +kernel
theorem nr16_11_07 : canonicalResiduals p16_11_07 6 t16_11_07 = [] := by decide +kernel
abbrev p16_11_08 := refine p16_11 (5,true) (some ⟨false,true,2⟩)
def t16_11_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 47 52 true (-2),
.cycle 7 50 true (-1),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.last 17 (5,false),
.cycle 6 50 true (-1),
.cycle 15 4 true (0),
.cycle 15 2 true (0),
.cycle 8 42 true (-1),
.last 22 (5,false),
.cycle 25 1 false (5),
.cycle 9 8 true (-1),
.cycle 12 6 true (-1),
.cycle 7 10 true (-1),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.last 17 (5,false),
.cycle 15 3 false (1),
.cycle 10 34 true (-1),
.cycle 31 1 false (5),
.cycle 5 12 true (-1),
.last 22 (5,false),
.cycle 32 24 true (0)]))
theorem c16_11_08 : canonicalCheck 89 p16_11_08 6 t16_11_08 = true := by decide +kernel
theorem nr16_11_08 : canonicalResiduals p16_11_08 6 t16_11_08 = [] := by decide +kernel
abbrev p16_11_09 := refine p16_11 (5,true) (some ⟨false,true,3⟩)
def t16_11_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c16_11_09 : canonicalCheck 89 p16_11_09 6 t16_11_09 = true := by decide +kernel
theorem nr16_11_09 : canonicalResiduals p16_11_09 6 t16_11_09 = [] := by decide +kernel
abbrev p16_11_10 := refine p16_11 (5,true) (some ⟨false,true,4⟩)
def t16_11_10 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 0 19 true (-1),
.last 32 (4,false),
.cycle 20 1 false (4),
.cycle 19 1 false (3),
.last 19 (4,false),
.cycle 18 1 false (4),
.cycle 0 19 true (-1),
.last 32 (4,false),
.cycle 20 1 false (6),
.cycle 19 1 false (5),
.last 19 (4,false),
.cycle 18 1 true (4),
.last 35 (4,false),
.last 23 (4,false),
.last 37 (4,false),
.cycle 19 1 false (3),
.last 19 (4,false),
.cycle 18 1 false (4),
.last 27 (4,false),
.cycle 1 18 true (-1),
.last 31 (4,false),
.cycle 15 10 true (1),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_11_10 : canonicalCheck 89 p16_11_10 6 t16_11_10 = true := by decide +kernel
theorem nr16_11_10 : canonicalResiduals p16_11_10 6 t16_11_10 = [] := by decide +kernel
abbrev p16_11_11 := refine p16_11 (5,true) (some ⟨false,true,5⟩)
def t16_11_11 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.cycle 20 1 false (4),
.cycle 19 1 false (3),
.last 19 (4,false),
.cycle 18 1 false (4),
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.cycle 20 1 false (6),
.cycle 19 1 false (5),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 14 17 true (0),
.cycle 17 5 true (3),
.cycle 14 19 true (0),
.cycle 19 1 false (3),
.last 19 (4,false),
.cycle 18 1 false (4),
.last 27 (4,false),
.cycle 1 18 true (-1),
.cycle 15 13 true (1),
.cycle 16 10 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_11_11 : canonicalCheck 89 p16_11_11 6 t16_11_11 = true := by decide +kernel
theorem nr16_11_11 : canonicalResiduals p16_11_11 6 t16_11_11 = [] := by decide +kernel
abbrev p16_11_12 := refine p16_11 (5,true) (some ⟨true,false,0⟩)
def t16_11_12 : PartialAudit := .closed (.cycle 9 6 true (-1))
theorem c16_11_12 : canonicalCheck 89 p16_11_12 6 t16_11_12 = true := by decide +kernel
theorem nr16_11_12 : canonicalResiduals p16_11_12 6 t16_11_12 = [] := by decide +kernel
abbrev p16_11_13 := refine p16_11 (5,true) (some ⟨true,false,1⟩)
def t16_11_13 : PartialAudit := .closed (.cycle 12 4 true (-1))
theorem c16_11_13 : canonicalCheck 89 p16_11_13 6 t16_11_13 = true := by decide +kernel
theorem nr16_11_13 : canonicalResiduals p16_11_13 6 t16_11_13 = [] := by decide +kernel
abbrev p16_11_14 := refine p16_11 (5,true) (some ⟨true,false,2⟩)
def t16_11_14 : PartialAudit := .closed (.cycle 7 8 true (-1))
theorem c16_11_14 : canonicalCheck 89 p16_11_14 6 t16_11_14 = true := by decide +kernel
theorem nr16_11_14 : canonicalResiduals p16_11_14 6 t16_11_14 = [] := by decide +kernel
abbrev p16_11_15 := refine p16_11 (5,true) (some ⟨true,false,3⟩)
def t16_11_15 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c16_11_15 : canonicalCheck 89 p16_11_15 6 t16_11_15 = true := by decide +kernel
theorem nr16_11_15 : canonicalResiduals p16_11_15 6 t16_11_15 = [] := by decide +kernel
abbrev p16_11_16 := refine p16_11 (5,true) (some ⟨true,false,4⟩)
def t16_11_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 15 21 false (1),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.last 16 (5,false),
.cycle 6 10 true (-1),
.cycle 15 4 true (-1),
.cycle 15 2 true (-1),
.cycle 8 8 true (-1),
.last 26 (5,false),
.cycle 14 2 true (-1),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.last 16 (5,false),
.cycle 15 3 false (0),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.last 26 (5,false),
.cycle 13 4 true (-1)]))
theorem c16_11_16 : canonicalCheck 89 p16_11_16 6 t16_11_16 = true := by decide +kernel
theorem nr16_11_16 : canonicalResiduals p16_11_16 6 t16_11_16 = [] := by decide +kernel
abbrev p16_11_17 := refine p16_11 (5,true) (some ⟨true,false,5⟩)
def t16_11_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.last 36 (4,false),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 15 1 false (-1),
.cycle 6 10 true (-1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 8 true (-1),
.last 27 (4,false),
.cycle 14 2 true (-1),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 15 1 false (-1),
.last 18 (4,false),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.last 27 (4,false),
.cycle 14 3 false (0)]))
theorem c16_11_17 : canonicalCheck 89 p16_11_17 6 t16_11_17 = true := by decide +kernel
theorem nr16_11_17 : canonicalResiduals p16_11_17 6 t16_11_17 = [] := by decide +kernel
abbrev p16_11_18 := refine p16_11 (5,true) (some ⟨true,true,0⟩)
def t16_11_18 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.cycle 15 25 false (1),
.cycle 21 10 true (-2),
.cycle 19 1 false (-1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-1),
.last 18 (5,false),
.cycle 6 12 true (-1),
.cycle 15 4 true (-1),
.cycle 16 2 true (-1),
.cycle 8 10 true (-1),
.cycle 13 26 true (-1),
.cycle 14 4 true (-1),
.cycle 9 9 false (1),
.cycle 12 7 false (1),
.cycle 7 11 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-1),
.last 18 (5,false),
.cycle 15 3 false (1),
.cycle 10 8 true (-1),
.cycle 12 6 true (-1),
.cycle 5 13 false (1),
.cycle 13 26 true (-1),
.cycle 11 8 true (-1)]))
theorem c16_11_18 : canonicalCheck 89 p16_11_18 6 t16_11_18 = true := by decide +kernel
theorem nr16_11_18 : canonicalResiduals p16_11_18 6 t16_11_18 = [] := by decide +kernel
abbrev p16_11_19 := refine p16_11 (5,true) (some ⟨true,true,1⟩)
def t16_11_19 : PartialAudit := .closed (.cycle 10 26 true (-1))
theorem c16_11_19 : canonicalCheck 89 p16_11_19 6 t16_11_19 = true := by decide +kernel
theorem nr16_11_19 : canonicalResiduals p16_11_19 6 t16_11_19 = [] := by decide +kernel
abbrev p16_11_20 := refine p16_11 (5,true) (some ⟨true,true,2⟩)
def t16_11_20 : PartialAudit := .closed (.cycle 15 16 true (0))
theorem c16_11_20 : canonicalCheck 89 p16_11_20 6 t16_11_20 = true := by decide +kernel
theorem nr16_11_20 : canonicalResiduals p16_11_20 6 t16_11_20 = [] := by decide +kernel
abbrev p16_11_21 := refine p16_11 (5,true) (some ⟨true,true,3⟩)
def t16_11_21 : PartialAudit := .closed (.cycle 5 10 true (-1))
theorem c16_11_21 : canonicalCheck 89 p16_11_21 6 t16_11_21 = true := by decide +kernel
theorem nr16_11_21 : canonicalResiduals p16_11_21 6 t16_11_21 = [] := by decide +kernel
abbrev p16_11_22 := refine p16_11 (5,true) (some ⟨true,true,4⟩)
def t16_11_22 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.last 27 (4,false),
.cycle 1 18 true (-1),
.last 31 (4,false),
.cycle 15 10 true (1),
.last 19 (4,false),
.last 21 (4,false),
.cycle 0 19 true (-1),
.last 32 (4,false),
.last 35 (4,false),
.cycle 8 14 true (-1),
.last 19 (4,false),
.cycle 18 1 true (4),
.last 35 (4,false),
.last 23 (4,false),
.last 37 (4,false),
.last 29 (4,false),
.last 19 (4,false),
.last 23 (4,false),
.last 27 (4,false),
.cycle 1 18 true (-1),
.last 31 (4,false),
.cycle 15 10 true (1),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_11_22 : canonicalCheck 89 p16_11_22 6 t16_11_22 = true := by decide +kernel
theorem nr16_11_22 : canonicalResiduals p16_11_22 6 t16_11_22 = [] := by decide +kernel
abbrev p16_11_23 := refine p16_11 (5,true) (some ⟨true,true,5⟩)
def t16_11_23 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.last 27 (4,false),
.cycle 14 16 true (0),
.last 24 (4,false),
.last 30 (4,false),
.last 21 (4,false),
.cycle 17 2 true (3),
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.cycle 14 15 true (0),
.cycle 14 12 true (0),
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 15 7 true (1),
.cycle 16 7 true (2),
.cycle 16 5 true (2),
.cycle 11 9 true (-1),
.cycle 17 3 true (3),
.cycle 16 3 true (2),
.cycle 14 15 true (0),
.cycle 14 14 true (0),
.cycle 14 13 true (0),
.cycle 11 10 true (-1),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c16_11_23 : canonicalCheck 89 p16_11_23 6 t16_11_23 = true := by decide +kernel
theorem nr16_11_23 : canonicalResiduals p16_11_23 6 t16_11_23 = [] := by decide +kernel
def k16_11 : Move → PartialAudit := byPartialMove [t16_11_00,t16_11_01,t16_11_02,t16_11_03,t16_11_04,t16_11_05,t16_11_06,t16_11_07,t16_11_08,t16_11_09,t16_11_10,t16_11_11,t16_11_12,t16_11_13,t16_11_14,t16_11_15,t16_11_16,t16_11_17,t16_11_18,t16_11_19,t16_11_20,t16_11_21,t16_11_22,t16_11_23]
def t16_11 : PartialAudit := .split 14 (5,true) k16_11
theorem q16_11 : zipQueryOK 89 p16_11 14 (5,true) = true := by decide
theorem ck16_11 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p16_11 (5,true) (some m)) (max 6 (m.next.val+1)) (k16_11 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_11_00
  · exact c16_11_06
  · exact c16_11_12
  · exact c16_11_18
  · exact c16_11_01
  · exact c16_11_07
  · exact c16_11_13
  · exact c16_11_19
  · exact c16_11_02
  · exact c16_11_08
  · exact c16_11_14
  · exact c16_11_20
  · exact c16_11_03
  · exact c16_11_09
  · exact c16_11_15
  · exact c16_11_21
  · exact c16_11_04
  · exact c16_11_10
  · exact c16_11_16
  · exact c16_11_22
  · exact c16_11_05
  · exact c16_11_11
  · exact c16_11_17
  · exact c16_11_23
theorem c16_11 : canonicalCheck 89 p16_11 6 t16_11 = true := by
  simp only [t16_11,canonicalCheck,q16_11,Bool.true_and]
  exact allMoves_of _ ck16_11
theorem nr16_11 : canonicalResiduals p16_11 6 t16_11 = [] := by
  unfold t16_11
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_11_00
  · exact nr16_11_06
  · exact nr16_11_12
  · exact nr16_11_18
  · exact nr16_11_01
  · exact nr16_11_07
  · exact nr16_11_13
  · exact nr16_11_19
  · exact nr16_11_02
  · exact nr16_11_08
  · exact nr16_11_14
  · exact nr16_11_20
  · exact nr16_11_03
  · exact nr16_11_09
  · exact nr16_11_15
  · exact nr16_11_21
  · exact nr16_11_04
  · exact nr16_11_10
  · exact nr16_11_16
  · exact nr16_11_22
  · exact nr16_11_05
  · exact nr16_11_11
  · exact nr16_11_17
  · exact nr16_11_23
abbrev p16_12 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,false,0⟩)
def t16_12 : PartialAudit := .closed (.cycle 9 5 false (1))
theorem c16_12 : canonicalCheck 89 p16_12 5 t16_12 = true := by decide +kernel
theorem nr16_12 : canonicalResiduals p16_12 5 t16_12 = [] := by decide +kernel
abbrev p16_13 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,false,1⟩)
def t16_13 : PartialAudit := .closed (.cycle 12 3 false (0))
theorem c16_13 : canonicalCheck 89 p16_13 5 t16_13 = true := by decide +kernel
theorem nr16_13 : canonicalResiduals p16_13 5 t16_13 = [] := by decide +kernel
abbrev p16_14 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,false,2⟩)
def t16_14 : PartialAudit := .closed (.cycle 7 7 false (1))
theorem c16_14 : canonicalCheck 89 p16_14 5 t16_14 = true := by decide +kernel
theorem nr16_14 : canonicalResiduals p16_14 5 t16_14 = [] := by decide +kernel
abbrev p16_15 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,false,3⟩)
def t16_15 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_15 : canonicalCheck 89 p16_15 5 t16_15 = true := by decide +kernel
theorem nr16_15 : canonicalResiduals p16_15 5 t16_15 = [] := by decide +kernel
abbrev p16_16 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,false,4⟩)
abbrev p16_16_00 := refine p16_16 (4,false) (some ⟨false,false,0⟩)
def t16_16_00 : PartialAudit := .closed (.cycle 13 6 false (-1))
theorem c16_16_00 : canonicalCheck 89 p16_16_00 5 t16_16_00 = true := by decide +kernel
theorem nr16_16_00 : canonicalResiduals p16_16_00 5 t16_16_00 = [] := by decide +kernel
abbrev p16_16_01 := refine p16_16 (4,false) (some ⟨false,false,1⟩)
def t16_16_01 : PartialAudit := .closed (.cycle 13 10 false (0))
theorem c16_16_01 : canonicalCheck 89 p16_16_01 5 t16_16_01 = true := by decide +kernel
theorem nr16_16_01 : canonicalResiduals p16_16_01 5 t16_16_01 = [] := by decide +kernel
abbrev p16_16_02 := refine p16_16 (4,false) (some ⟨false,false,2⟩)
def t16_16_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_16_02 : canonicalCheck 89 p16_16_02 5 t16_16_02 = true := by decide +kernel
theorem nr16_16_02 : canonicalResiduals p16_16_02 5 t16_16_02 = [] := by decide +kernel
abbrev p16_16_03 := refine p16_16 (4,false) (some ⟨false,false,3⟩)
def t16_16_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_16_03 : canonicalCheck 89 p16_16_03 5 t16_16_03 = true := by decide +kernel
theorem nr16_16_03 : canonicalResiduals p16_16_03 5 t16_16_03 = [] := by decide +kernel
abbrev p16_16_04 := refine p16_16 (4,false) (some ⟨false,false,4⟩)
def t16_16_04 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_16_04 : canonicalCheck 89 p16_16_04 5 t16_16_04 = true := by decide +kernel
theorem nr16_16_04 : canonicalResiduals p16_16_04 5 t16_16_04 = [] := by decide +kernel
abbrev p16_16_05 := refine p16_16 (4,false) (some ⟨false,false,5⟩)
def t16_16_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 13 13 false (0),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.cycle 14 2 true (-3),
.last 17 (5,true),
.cycle 13 11 false (0),
.cycle 12 5 false (0),
.cycle 13 13 false (0),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 13 8 false (0),
.cycle 13 6 false (-1),
.cycle 13 10 false (0),
.cycle 8 9 false (1),
.last 17 (5,true),
.last 17 (5,true)]))
theorem c16_16_05 : canonicalCheck 89 p16_16_05 6 t16_16_05 = true := by decide +kernel
theorem nr16_16_05 : canonicalResiduals p16_16_05 6 t16_16_05 = [] := by decide +kernel
abbrev p16_16_06 := refine p16_16 (4,false) (some ⟨false,true,0⟩)
def t16_16_06 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c16_16_06 : canonicalCheck 89 p16_16_06 5 t16_16_06 = true := by decide +kernel
theorem nr16_16_06 : canonicalResiduals p16_16_06 5 t16_16_06 = [] := by decide +kernel
abbrev p16_16_07 := refine p16_16 (4,false) (some ⟨false,true,1⟩)
def t16_16_07 : PartialAudit := .closed (.cycle 14 4 true (-2))
theorem c16_16_07 : canonicalCheck 89 p16_16_07 5 t16_16_07 = true := by decide +kernel
theorem nr16_16_07 : canonicalResiduals p16_16_07 5 t16_16_07 = [] := by decide +kernel
abbrev p16_16_08 := refine p16_16 (4,false) (some ⟨false,true,2⟩)
def t16_16_08 : PartialAudit := .closed (.cycle 14 2 true (-2))
theorem c16_16_08 : canonicalCheck 89 p16_16_08 5 t16_16_08 = true := by decide +kernel
theorem nr16_16_08 : canonicalResiduals p16_16_08 5 t16_16_08 = [] := by decide +kernel
abbrev p16_16_09 := refine p16_16 (4,false) (some ⟨false,true,3⟩)
def t16_16_09 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c16_16_09 : canonicalCheck 89 p16_16_09 5 t16_16_09 = true := by decide +kernel
theorem nr16_16_09 : canonicalResiduals p16_16_09 5 t16_16_09 = [] := by decide +kernel
abbrev p16_16_10 := refine p16_16 (4,false) (some ⟨false,true,4⟩)
def t16_16_10 : PartialAudit := .closed (.cycle 13 2 true (-2))
theorem c16_16_10 : canonicalCheck 89 p16_16_10 5 t16_16_10 = true := by decide +kernel
theorem nr16_16_10 : canonicalResiduals p16_16_10 5 t16_16_10 = [] := by decide +kernel
abbrev p16_16_11 := refine p16_16 (4,false) (some ⟨false,true,5⟩)
def t16_16_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 13 7 false (0),
.cycle 13 11 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 6 10 true (-2),
.cycle 14 26 true (-2),
.cycle 29 1 false (5),
.cycle 8 8 true (-2),
.last 29 (5,false),
.last 20 (5,false),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.cycle 14 2 true (-2),
.last 16 (5,false),
.cycle 14 4 true (-2),
.cycle 10 6 true (-2),
.cycle 12 4 true (-2),
.cycle 5 11 false (1),
.cycle 13 4 true (-2),
.last 20 (5,false)]))
theorem c16_16_11 : canonicalCheck 89 p16_16_11 6 t16_16_11 = true := by decide +kernel
theorem nr16_16_11 : canonicalResiduals p16_16_11 6 t16_16_11 = [] := by decide +kernel
abbrev p16_16_12 := refine p16_16 (4,false) (some ⟨true,false,0⟩)
def t16_16_12 : PartialAudit := .closed (.cycle 9 6 false (1))
theorem c16_16_12 : canonicalCheck 89 p16_16_12 5 t16_16_12 = true := by decide +kernel
theorem nr16_16_12 : canonicalResiduals p16_16_12 5 t16_16_12 = [] := by decide +kernel
abbrev p16_16_13 := refine p16_16 (4,false) (some ⟨true,false,1⟩)
def t16_16_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c16_16_13 : canonicalCheck 89 p16_16_13 5 t16_16_13 = true := by decide +kernel
theorem nr16_16_13 : canonicalResiduals p16_16_13 5 t16_16_13 = [] := by decide +kernel
abbrev p16_16_14 := refine p16_16 (4,false) (some ⟨true,false,2⟩)
def t16_16_14 : PartialAudit := .closed (.cycle 7 8 false (1))
theorem c16_16_14 : canonicalCheck 89 p16_16_14 5 t16_16_14 = true := by decide +kernel
theorem nr16_16_14 : canonicalResiduals p16_16_14 5 t16_16_14 = [] := by decide +kernel
abbrev p16_16_15 := refine p16_16 (4,false) (some ⟨true,false,3⟩)
def t16_16_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_16_15 : canonicalCheck 89 p16_16_15 5 t16_16_15 = true := by decide +kernel
theorem nr16_16_15 : canonicalResiduals p16_16_15 5 t16_16_15 = [] := by decide +kernel
abbrev p16_16_16 := refine p16_16 (4,false) (some ⟨true,false,4⟩)
def t16_16_16 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_16_16 : canonicalCheck 89 p16_16_16 5 t16_16_16 = true := by decide +kernel
theorem nr16_16_16 : canonicalResiduals p16_16_16 5 t16_16_16 = [] := by decide +kernel
abbrev p16_16_17 := refine p16_16 (4,false) (some ⟨true,false,5⟩)
def t16_16_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 13 7 false (-1),
.cycle 13 11 false (-1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 6 10 false (1),
.cycle 14 5 false (-1),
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
theorem c16_16_17 : canonicalCheck 89 p16_16_17 6 t16_16_17 = true := by decide +kernel
theorem nr16_16_17 : canonicalResiduals p16_16_17 6 t16_16_17 = [] := by decide +kernel
abbrev p16_16_18 := refine p16_16 (4,false) (some ⟨true,true,0⟩)
def t16_16_18 : PartialAudit := .closed (.cycle 14 3 false (-1))
theorem c16_16_18 : canonicalCheck 89 p16_16_18 5 t16_16_18 = true := by decide +kernel
theorem nr16_16_18 : canonicalResiduals p16_16_18 5 t16_16_18 = [] := by decide +kernel
abbrev p16_16_19 := refine p16_16 (4,false) (some ⟨true,true,1⟩)
def t16_16_19 : PartialAudit := .closed (.cycle 10 5 false (1))
theorem c16_16_19 : canonicalCheck 89 p16_16_19 5 t16_16_19 = true := by decide +kernel
theorem nr16_16_19 : canonicalResiduals p16_16_19 5 t16_16_19 = [] := by decide +kernel
abbrev p16_16_20 := refine p16_16 (4,false) (some ⟨true,true,2⟩)
def t16_16_20 : PartialAudit := .closed (.cycle 12 3 false (0))
theorem c16_16_20 : canonicalCheck 89 p16_16_20 5 t16_16_20 = true := by decide +kernel
theorem nr16_16_20 : canonicalResiduals p16_16_20 5 t16_16_20 = [] := by decide +kernel
abbrev p16_16_21 := refine p16_16 (4,false) (some ⟨true,true,3⟩)
def t16_16_21 : PartialAudit := .closed (.cycle 5 10 false (1))
theorem c16_16_21 : canonicalCheck 89 p16_16_21 5 t16_16_21 = true := by decide +kernel
theorem nr16_16_21 : canonicalResiduals p16_16_21 5 t16_16_21 = [] := by decide +kernel
abbrev p16_16_22 := refine p16_16 (4,false) (some ⟨true,true,4⟩)
def t16_16_22 : PartialAudit := .closed (.cycle 13 3 false (-1))
theorem c16_16_22 : canonicalCheck 89 p16_16_22 5 t16_16_22 = true := by decide +kernel
theorem nr16_16_22 : canonicalResiduals p16_16_22 5 t16_16_22 = [] := by decide +kernel
abbrev p16_16_23 := refine p16_16 (4,false) (some ⟨true,true,5⟩)
def t16_16_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 13 14 false (1),
.cycle 13 9 false (1),
.cycle 14 3 false (-1),
.cycle 13 12 false (1),
.cycle 13 3 false (-1),
.last 17 (5,false),
.cycle 13 11 false (1),
.cycle 14 26 true (-2),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 5, 32, 64, 64],[5, 1, 4, 5, 4, 4, 64],112⟩,
.cycle 13 9 false (1),
.last 29 (5,false),
.last 20 (5,false),
.cycle 6 10 false (1),
.cycle 14 5 false (-1),
.cycle 14 3 false (-1),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 17 (5,false),
.cycle 11 5 false (1),
.cycle 13 7 false (1),
.cycle 13 5 false (0),
.cycle 14 5 false (0),
.cycle 13 5 false (0),
.last 20 (5,false)]))
theorem c16_16_23 : canonicalCheck 89 p16_16_23 6 t16_16_23 = true := by decide +kernel
theorem nr16_16_23 : canonicalResiduals p16_16_23 6 t16_16_23 = [] := by decide +kernel
def k16_16 : Move → PartialAudit := byPartialMove [t16_16_00,t16_16_01,t16_16_02,t16_16_03,t16_16_04,t16_16_05,t16_16_06,t16_16_07,t16_16_08,t16_16_09,t16_16_10,t16_16_11,t16_16_12,t16_16_13,t16_16_14,t16_16_15,t16_16_16,t16_16_17,t16_16_18,t16_16_19,t16_16_20,t16_16_21,t16_16_22,t16_16_23]
def t16_16 : PartialAudit := .split 14 (4,false) k16_16
theorem q16_16 : zipQueryOK 89 p16_16 14 (4,false) = true := by decide
theorem ck16_16 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_16 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_16 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_16_00
  · exact c16_16_06
  · exact c16_16_12
  · exact c16_16_18
  · exact c16_16_01
  · exact c16_16_07
  · exact c16_16_13
  · exact c16_16_19
  · exact c16_16_02
  · exact c16_16_08
  · exact c16_16_14
  · exact c16_16_20
  · exact c16_16_03
  · exact c16_16_09
  · exact c16_16_15
  · exact c16_16_21
  · exact c16_16_04
  · exact c16_16_10
  · exact c16_16_16
  · exact c16_16_22
  · exact c16_16_05
  · exact c16_16_11
  · exact c16_16_17
  · exact c16_16_23
theorem c16_16 : canonicalCheck 89 p16_16 5 t16_16 = true := by
  simp only [t16_16,canonicalCheck,q16_16,Bool.true_and]
  exact allMoves_of _ ck16_16
theorem nr16_16 : canonicalResiduals p16_16 5 t16_16 = [] := by
  unfold t16_16
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_16_00
  · exact nr16_16_06
  · exact nr16_16_12
  · exact nr16_16_18
  · exact nr16_16_01
  · exact nr16_16_07
  · exact nr16_16_13
  · exact nr16_16_19
  · exact nr16_16_02
  · exact nr16_16_08
  · exact nr16_16_14
  · exact nr16_16_20
  · exact nr16_16_03
  · exact nr16_16_09
  · exact nr16_16_15
  · exact nr16_16_21
  · exact nr16_16_04
  · exact nr16_16_10
  · exact nr16_16_16
  · exact nr16_16_22
  · exact nr16_16_05
  · exact nr16_16_11
  · exact nr16_16_17
  · exact nr16_16_23
end BB6.Agent19Raw40.Raw40C1LC1RA
