import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p4_10 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,true,4⟩)
abbrev p4_10_00 := refine p4_10 (4,false) (some ⟨false,false,0⟩)
def t4_10_00 : PartialAudit := .closed (.cycle 12 30 true (-1))
theorem c4_10_00 : canonicalCheck 89 p4_10_00 5 t4_10_00 = true := by decide +kernel
theorem nr4_10_00 : canonicalResiduals p4_10_00 5 t4_10_00 = [] := by decide +kernel
abbrev p4_10_01 := refine p4_10 (4,false) (some ⟨false,false,1⟩)
def t4_10_01 : PartialAudit := .closed (.cycle 7 42 true (-1))
theorem c4_10_01 : canonicalCheck 89 p4_10_01 5 t4_10_01 = true := by decide +kernel
theorem nr4_10_01 : canonicalResiduals p4_10_01 5 t4_10_01 = [] := by decide +kernel
abbrev p4_10_02 := refine p4_10 (4,false) (some ⟨false,false,2⟩)
def t4_10_02 : PartialAudit := .closed (.cycle 16 1 false (0))
theorem c4_10_02 : canonicalCheck 89 p4_10_02 5 t4_10_02 = true := by decide +kernel
theorem nr4_10_02 : canonicalResiduals p4_10_02 5 t4_10_02 = [] := by decide +kernel
abbrev p4_10_03 := refine p4_10 (4,false) (some ⟨false,false,3⟩)
def t4_10_03 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c4_10_03 : canonicalCheck 89 p4_10_03 5 t4_10_03 = true := by decide +kernel
theorem nr4_10_03 : canonicalResiduals p4_10_03 5 t4_10_03 = [] := by decide +kernel
abbrev p4_10_04 := refine p4_10 (4,false) (some ⟨false,false,4⟩)
def t4_10_04 : PartialAudit := .closed (.cycle 14 1 false (0))
theorem c4_10_04 : canonicalCheck 89 p4_10_04 5 t4_10_04 = true := by decide +kernel
theorem nr4_10_04 : canonicalResiduals p4_10_04 5 t4_10_04 = [] := by decide +kernel
abbrev p4_10_05 := refine p4_10 (4,false) (some ⟨false,false,5⟩)
def t4_10_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 31 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 14 2 false (0),
.cycle 15 1 false (-1),
.cycle 9 34 true (-1),
.cycle 17 22 true (0),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.cycle 14 2 true (-1),
.last 17 (5,true),
.cycle 11 26 false (2),
.cycle 12 5 false (0),
.far false 4 ⟨0,[0, 1, 2, 1, 3, 3, 3, 3],[128, 256, 8, 0, 128, 64, 128, 256, 32768, 33216, 16777216, 33216, 524288, 1048576, 2097152, 33216, 33216, 64, 524288, 1048576, 2097152, 20742592, 20742592, 20742592, 16777216],[64, 64, 256, 64, 16, 16777216, 33216, 64, 33216, 33216, 65536, 16777216, 64, 262144, 16777216, 64, 4194304, 16777216, 20742592, 262144, 20742592, 20742592, 4194304, 16777216, 16777216],33321984⟩,
.cycle 16 1 false (-2),
.cycle 14 2 false (0),
.cycle 15 1 false (-1),
.cycle 9 34 true (-1),
.cycle 12 30 true (-1),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 17 (5,true),
.last 17 (5,true)]))
theorem c4_10_05 : canonicalCheck 89 p4_10_05 6 t4_10_05 = true := by decide +kernel
theorem nr4_10_05 : canonicalResiduals p4_10_05 6 t4_10_05 = [] := by decide +kernel
abbrev p4_10_06 := refine p4_10 (4,false) (some ⟨false,true,0⟩)
def t4_10_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c4_10_06 : canonicalCheck 89 p4_10_06 5 t4_10_06 = true := by decide +kernel
theorem nr4_10_06 : canonicalResiduals p4_10_06 5 t4_10_06 = [] := by decide +kernel
abbrev p4_10_07 := refine p4_10 (4,false) (some ⟨false,true,1⟩)
def t4_10_07 : PartialAudit := .closed (.cycle 12 22 true (-1))
theorem c4_10_07 : canonicalCheck 89 p4_10_07 5 t4_10_07 = true := by decide +kernel
theorem nr4_10_07 : canonicalResiduals p4_10_07 5 t4_10_07 = [] := by decide +kernel
abbrev p4_10_08 := refine p4_10 (4,false) (some ⟨false,true,2⟩)
def t4_10_08 : PartialAudit := .closed (.cycle 28 1 false (4))
theorem c4_10_08 : canonicalCheck 89 p4_10_08 5 t4_10_08 = true := by decide +kernel
theorem nr4_10_08 : canonicalResiduals p4_10_08 5 t4_10_08 = [] := by decide +kernel
abbrev p4_10_09 := refine p4_10 (4,false) (some ⟨false,true,3⟩)
def t4_10_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c4_10_09 : canonicalCheck 89 p4_10_09 5 t4_10_09 = true := by decide +kernel
theorem nr4_10_09 : canonicalResiduals p4_10_09 5 t4_10_09 = [] := by decide +kernel
abbrev p4_10_10 := refine p4_10 (4,false) (some ⟨false,true,4⟩)
def t4_10_10 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c4_10_10 : canonicalCheck 89 p4_10_10 5 t4_10_10 = true := by decide +kernel
theorem nr4_10_10 : canonicalResiduals p4_10_10 5 t4_10_10 = [] := by decide +kernel
abbrev p4_10_11 := refine p4_10 (4,false) (some ⟨false,true,5⟩)
def t4_10_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 0 22 true (-1),
.cycle 30 26 true (1),
.cycle 17 1 false (1),
.cycle 16 1 false (0),
.last 17 (5,false),
.last 16 (5,false),
.cycle 0 26 true (-1),
.last 20 (5,false),
.last 18 (5,false),
.cycle 24 1 false (4),
.last 19 (5,false),
.last 18 (5,false),
.cycle 9 34 true (-1),
.last 30 (5,false),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.cycle 14 2 true (0),
.last 16 (5,false),
.last 19 (5,false),
.cycle 1 21 true (-1),
.last 34 (5,false),
.cycle 30 9 true (1),
.last 19 (5,false),
.last 18 (5,false)]))
theorem c4_10_11 : canonicalCheck 89 p4_10_11 6 t4_10_11 = true := by decide +kernel
theorem nr4_10_11 : canonicalResiduals p4_10_11 6 t4_10_11 = [] := by decide +kernel
abbrev p4_10_12 := refine p4_10 (4,false) (some ⟨true,false,0⟩)
def t4_10_12 : PartialAudit := .closed (.cycle 9 6 true (-1))
theorem c4_10_12 : canonicalCheck 89 p4_10_12 5 t4_10_12 = true := by decide +kernel
theorem nr4_10_12 : canonicalResiduals p4_10_12 5 t4_10_12 = [] := by decide +kernel
abbrev p4_10_13 := refine p4_10 (4,false) (some ⟨true,false,1⟩)
def t4_10_13 : PartialAudit := .closed (.cycle 12 4 true (-1))
theorem c4_10_13 : canonicalCheck 89 p4_10_13 5 t4_10_13 = true := by decide +kernel
theorem nr4_10_13 : canonicalResiduals p4_10_13 5 t4_10_13 = [] := by decide +kernel
abbrev p4_10_14 := refine p4_10 (4,false) (some ⟨true,false,2⟩)
def t4_10_14 : PartialAudit := .closed (.cycle 7 8 true (-1))
theorem c4_10_14 : canonicalCheck 89 p4_10_14 5 t4_10_14 = true := by decide +kernel
theorem nr4_10_14 : canonicalResiduals p4_10_14 5 t4_10_14 = [] := by decide +kernel
abbrev p4_10_15 := refine p4_10 (4,false) (some ⟨true,false,3⟩)
def t4_10_15 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c4_10_15 : canonicalCheck 89 p4_10_15 5 t4_10_15 = true := by decide +kernel
theorem nr4_10_15 : canonicalResiduals p4_10_15 5 t4_10_15 = [] := by decide +kernel
abbrev p4_10_16 := refine p4_10 (4,false) (some ⟨true,false,4⟩)
def t4_10_16 : PartialAudit := .closed (.cycle 14 1 false (0))
theorem c4_10_16 : canonicalCheck 89 p4_10_16 5 t4_10_16 = true := by decide +kernel
theorem nr4_10_16 : canonicalResiduals p4_10_16 5 t4_10_16 = [] := by decide +kernel
abbrev p4_10_17 := refine p4_10 (4,false) (some ⟨true,false,5⟩)
def t4_10_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 11 54 false (1),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 14 2 false (0),
.cycle 15 1 false (-1),
.cycle 6 10 true (-1),
.last 33 (5,true),
.cycle 14 3 false (0),
.cycle 8 8 true (-1),
.cycle 19 3 true (3),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.cycle 14 2 false (0),
.cycle 15 1 false (-1),
.cycle 14 4 false (0),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.cycle 19 3 true (3),
.last 16 (5,true)]))
theorem c4_10_17 : canonicalCheck 89 p4_10_17 6 t4_10_17 = true := by decide +kernel
theorem nr4_10_17 : canonicalResiduals p4_10_17 6 t4_10_17 = [] := by decide +kernel
abbrev p4_10_18 := refine p4_10 (4,false) (some ⟨true,true,0⟩)
def t4_10_18 : PartialAudit := .closed (.cycle 9 42 true (-1))
theorem c4_10_18 : canonicalCheck 89 p4_10_18 5 t4_10_18 = true := by decide +kernel
theorem nr4_10_18 : canonicalResiduals p4_10_18 5 t4_10_18 = [] := by decide +kernel
abbrev p4_10_19 := refine p4_10 (4,false) (some ⟨true,true,1⟩)
def t4_10_19 : PartialAudit := .closed (.cycle 10 26 true (-1))
theorem c4_10_19 : canonicalCheck 89 p4_10_19 5 t4_10_19 = true := by decide +kernel
theorem nr4_10_19 : canonicalResiduals p4_10_19 5 t4_10_19 = [] := by decide +kernel
abbrev p4_10_20 := refine p4_10 (4,false) (some ⟨true,true,2⟩)
def t4_10_20 : PartialAudit := .closed (.cycle 15 16 true (0))
theorem c4_10_20 : canonicalCheck 89 p4_10_20 5 t4_10_20 = true := by decide +kernel
theorem nr4_10_20 : canonicalResiduals p4_10_20 5 t4_10_20 = [] := by decide +kernel
abbrev p4_10_21 := refine p4_10 (4,false) (some ⟨true,true,3⟩)
def t4_10_21 : PartialAudit := .closed (.cycle 5 10 true (-1))
theorem c4_10_21 : canonicalCheck 89 p4_10_21 5 t4_10_21 = true := by decide +kernel
theorem nr4_10_21 : canonicalResiduals p4_10_21 5 t4_10_21 = [] := by decide +kernel
abbrev p4_10_22 := refine p4_10 (4,false) (some ⟨true,true,4⟩)
def t4_10_22 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c4_10_22 : canonicalCheck 89 p4_10_22 5 t4_10_22 = true := by decide +kernel
theorem nr4_10_22 : canonicalResiduals p4_10_22 5 t4_10_22 = [] := by decide +kernel
abbrev p4_10_23 := refine p4_10 (4,false) (some ⟨true,true,5⟩)
def t4_10_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 31 30 true (1),
.last 34 (5,false),
.last 18 (5,false),
.cycle 27 26 true (1),
.last 24 (5,false),
.last 17 (5,false),
.cycle 0 26 true (-1),
.last 20 (5,false),
.last 18 (5,false),
.cycle 26 22 true (1),
.last 19 (5,false),
.last 18 (5,false),
.cycle 6 10 true (-1),
.last 20 (5,false),
.last 18 (5,false),
.cycle 8 8 true (-1),
.last 21 (5,false),
.last 17 (5,false),
.cycle 11 26 true (-1),
.last 30 (5,false),
.cycle 2 18 true (-1),
.last 20 (5,false),
.last 19 (5,false),
.last 18 (5,false)]))
theorem c4_10_23 : canonicalCheck 89 p4_10_23 6 t4_10_23 = true := by decide +kernel
theorem nr4_10_23 : canonicalResiduals p4_10_23 6 t4_10_23 = [] := by decide +kernel
def k4_10 : Move → PartialAudit := byPartialMove [t4_10_00,t4_10_01,t4_10_02,t4_10_03,t4_10_04,t4_10_05,t4_10_06,t4_10_07,t4_10_08,t4_10_09,t4_10_10,t4_10_11,t4_10_12,t4_10_13,t4_10_14,t4_10_15,t4_10_16,t4_10_17,t4_10_18,t4_10_19,t4_10_20,t4_10_21,t4_10_22,t4_10_23]
def t4_10 : PartialAudit := .split 14 (4,false) k4_10
theorem q4_10 : zipQueryOK 89 p4_10 14 (4,false) = true := by decide
theorem ck4_10 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p4_10 (4,false) (some m)) (max 5 (m.next.val+1)) (k4_10 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_10_00
  · exact c4_10_06
  · exact c4_10_12
  · exact c4_10_18
  · exact c4_10_01
  · exact c4_10_07
  · exact c4_10_13
  · exact c4_10_19
  · exact c4_10_02
  · exact c4_10_08
  · exact c4_10_14
  · exact c4_10_20
  · exact c4_10_03
  · exact c4_10_09
  · exact c4_10_15
  · exact c4_10_21
  · exact c4_10_04
  · exact c4_10_10
  · exact c4_10_16
  · exact c4_10_22
  · exact c4_10_05
  · exact c4_10_11
  · exact c4_10_17
  · exact c4_10_23
theorem c4_10 : canonicalCheck 89 p4_10 5 t4_10 = true := by
  simp only [t4_10,canonicalCheck,q4_10,Bool.true_and]
  exact allMoves_of _ ck4_10
theorem nr4_10 : canonicalResiduals p4_10 5 t4_10 = [] := by
  unfold t4_10
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_10_00
  · exact nr4_10_06
  · exact nr4_10_12
  · exact nr4_10_18
  · exact nr4_10_01
  · exact nr4_10_07
  · exact nr4_10_13
  · exact nr4_10_19
  · exact nr4_10_02
  · exact nr4_10_08
  · exact nr4_10_14
  · exact nr4_10_20
  · exact nr4_10_03
  · exact nr4_10_09
  · exact nr4_10_15
  · exact nr4_10_21
  · exact nr4_10_04
  · exact nr4_10_10
  · exact nr4_10_16
  · exact nr4_10_22
  · exact nr4_10_05
  · exact nr4_10_11
  · exact nr4_10_17
  · exact nr4_10_23
abbrev p4_11 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,true,5⟩)
abbrev p4_11_00 := refine p4_11 (5,false) (some ⟨false,false,0⟩)
def t4_11_00 : PartialAudit := .closed (.cycle 12 30 true (-1))
theorem c4_11_00 : canonicalCheck 89 p4_11_00 6 t4_11_00 = true := by decide +kernel
theorem nr4_11_00 : canonicalResiduals p4_11_00 6 t4_11_00 = [] := by decide +kernel
abbrev p4_11_01 := refine p4_11 (5,false) (some ⟨false,false,1⟩)
def t4_11_01 : PartialAudit := .closed (.cycle 7 42 true (-1))
theorem c4_11_01 : canonicalCheck 89 p4_11_01 6 t4_11_01 = true := by decide +kernel
theorem nr4_11_01 : canonicalResiduals p4_11_01 6 t4_11_01 = [] := by decide +kernel
abbrev p4_11_02 := refine p4_11 (5,false) (some ⟨false,false,2⟩)
def t4_11_02 : PartialAudit := .closed (.cycle 16 1 false (0))
theorem c4_11_02 : canonicalCheck 89 p4_11_02 6 t4_11_02 = true := by decide +kernel
theorem nr4_11_02 : canonicalResiduals p4_11_02 6 t4_11_02 = [] := by decide +kernel
abbrev p4_11_03 := refine p4_11 (5,false) (some ⟨false,false,3⟩)
def t4_11_03 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c4_11_03 : canonicalCheck 89 p4_11_03 6 t4_11_03 = true := by decide +kernel
theorem nr4_11_03 : canonicalResiduals p4_11_03 6 t4_11_03 = [] := by decide +kernel
abbrev p4_11_04 := refine p4_11 (5,false) (some ⟨false,false,4⟩)
def t4_11_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 22 20 false (2),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 14 2 false (0),
.cycle 9 34 true (-1),
.cycle 17 22 true (0),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 18 (5,true),
.cycle 14 2 true (-1),
.cycle 15 12 false (2),
.cycle 12 5 false (0),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 1, 1, 2, 64],[1, 1, 2, 1, 32, 64, 64],64⟩,
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 14 2 false (0),
.cycle 9 34 true (-1),
.cycle 12 30 true (-1),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 18 (5,true),
.cycle 13 4 true (-1)]))
theorem c4_11_04 : canonicalCheck 89 p4_11_04 6 t4_11_04 = true := by decide +kernel
theorem nr4_11_04 : canonicalResiduals p4_11_04 6 t4_11_04 = [] := by decide +kernel
abbrev p4_11_05 := refine p4_11 (5,false) (some ⟨false,false,5⟩)
def t4_11_05 : PartialAudit := .closed (.cycle 14 1 false (0))
theorem c4_11_05 : canonicalCheck 89 p4_11_05 6 t4_11_05 = true := by decide +kernel
theorem nr4_11_05 : canonicalResiduals p4_11_05 6 t4_11_05 = [] := by decide +kernel
abbrev p4_11_06 := refine p4_11 (5,false) (some ⟨false,true,0⟩)
def t4_11_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c4_11_06 : canonicalCheck 89 p4_11_06 6 t4_11_06 = true := by decide +kernel
theorem nr4_11_06 : canonicalResiduals p4_11_06 6 t4_11_06 = [] := by decide +kernel
abbrev p4_11_07 := refine p4_11 (5,false) (some ⟨false,true,1⟩)
def t4_11_07 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.cycle 7 34 true (-1),
.cycle 8 15 false (2),
.cycle 20 1 false (0),
.cycle 19 1 false (-1),
.cycle 18 1 false (0),
.cycle 7 34 true (-1),
.cycle 9 26 true (-1),
.cycle 12 22 true (-1),
.cycle 7 30 true (-1),
.cycle 19 1 false (1),
.last 21 (5,true),
.cycle 14 26 true (0),
.cycle 9 30 true (-1),
.cycle 12 30 true (-1),
.cycle 9 34 true (-1),
.cycle 19 1 false (-1),
.cycle 18 1 false (0),
.cycle 9 30 true (-1),
.cycle 9 26 true (-1),
.cycle 12 22 true (-1),
.cycle 7 30 true (-1),
.cycle 8 12 true (-1),
.last 21 (5,true),
.cycle 14 26 true (0)]))
theorem c4_11_07 : canonicalCheck 89 p4_11_07 6 t4_11_07 = true := by decide +kernel
theorem nr4_11_07 : canonicalResiduals p4_11_07 6 t4_11_07 = [] := by decide +kernel
abbrev p4_11_08 := refine p4_11 (5,false) (some ⟨false,true,2⟩)
def t4_11_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 29 30 true (-1),
.cycle 8 13 false (1),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.cycle 19 1 false (1),
.cycle 0 25 true (-1),
.cycle 41 1 false (7),
.cycle 28 1 false (4),
.cycle 17 1 false (1),
.last 19 (5,true),
.cycle 25 1 false (5),
.cycle 27 26 true (1),
.cycle 36 1 false (4),
.cycle 31 30 true (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.cycle 14 3 false (1),
.cycle 9 25 true (-1),
.cycle 1 22 true (-1),
.cycle 30 26 true (1),
.cycle 8 10 true (-1),
.last 19 (5,true),
.cycle 32 24 true (0)]))
theorem c4_11_08 : canonicalCheck 89 p4_11_08 6 t4_11_08 = true := by decide +kernel
theorem nr4_11_08 : canonicalResiduals p4_11_08 6 t4_11_08 = [] := by decide +kernel
abbrev p4_11_09 := refine p4_11 (5,false) (some ⟨false,true,3⟩)
def t4_11_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c4_11_09 : canonicalCheck 89 p4_11_09 6 t4_11_09 = true := by decide +kernel
theorem nr4_11_09 : canonicalResiduals p4_11_09 6 t4_11_09 = [] := by decide +kernel
abbrev p4_11_10 := refine p4_11 (5,false) (some ⟨false,true,4⟩)
def t4_11_10 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 22 (4,false),
.last 45 (4,false),
.cycle 18 1 false (2),
.cycle 17 1 false (1),
.last 17 (4,false),
.last 18 (4,false),
.last 45 (4,false),
.last 26 (4,false),
.last 18 (4,false),
.last 41 (4,false),
.last 19 (4,false),
.last 19 (4,false),
.last 25 (4,false),
.last 23 (4,false),
.last 27 (4,false),
.cycle 17 1 false (1),
.last 17 (4,false),
.last 23 (4,false),
.last 19 (4,false),
.last 37 (4,false),
.last 20 (4,false),
.last 29 (4,false),
.last 19 (4,false),
.last 19 (4,false)]))
theorem c4_11_10 : canonicalCheck 89 p4_11_10 6 t4_11_10 = true := by decide +kernel
theorem nr4_11_10 : canonicalResiduals p4_11_10 6 t4_11_10 = [] := by decide +kernel
abbrev p4_11_11 := refine p4_11 (5,false) (some ⟨false,true,5⟩)
def t4_11_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 0 22 true (-1),
.cycle 30 26 true (1),
.cycle 17 1 false (1),
.cycle 16 1 false (0),
.last 16 (4,false),
.cycle 22 1 true (2),
.cycle 0 26 true (-1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 24 1 false (4),
.last 18 (4,false),
.cycle 18 1 true (4),
.cycle 9 34 true (-1),
.cycle 29 1 true (3),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 16 (4,false),
.cycle 14 2 true (0),
.last 18 (4,false),
.cycle 1 21 true (-1),
.cycle 33 1 true (5),
.cycle 30 9 true (1),
.last 18 (4,false),
.cycle 18 1 true (4)]))
theorem c4_11_11 : canonicalCheck 89 p4_11_11 6 t4_11_11 = true := by decide +kernel
theorem nr4_11_11 : canonicalResiduals p4_11_11 6 t4_11_11 = [] := by decide +kernel
abbrev p4_11_12 := refine p4_11 (5,false) (some ⟨true,false,0⟩)
def t4_11_12 : PartialAudit := .closed (.cycle 9 6 true (-1))
theorem c4_11_12 : canonicalCheck 89 p4_11_12 6 t4_11_12 = true := by decide +kernel
theorem nr4_11_12 : canonicalResiduals p4_11_12 6 t4_11_12 = [] := by decide +kernel
abbrev p4_11_13 := refine p4_11 (5,false) (some ⟨true,false,1⟩)
def t4_11_13 : PartialAudit := .closed (.cycle 12 4 true (-1))
theorem c4_11_13 : canonicalCheck 89 p4_11_13 6 t4_11_13 = true := by decide +kernel
theorem nr4_11_13 : canonicalResiduals p4_11_13 6 t4_11_13 = [] := by decide +kernel
abbrev p4_11_14 := refine p4_11 (5,false) (some ⟨true,false,2⟩)
def t4_11_14 : PartialAudit := .closed (.cycle 7 8 true (-1))
theorem c4_11_14 : canonicalCheck 89 p4_11_14 6 t4_11_14 = true := by decide +kernel
theorem nr4_11_14 : canonicalResiduals p4_11_14 6 t4_11_14 = [] := by decide +kernel
abbrev p4_11_15 := refine p4_11 (5,false) (some ⟨true,false,3⟩)
def t4_11_15 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c4_11_15 : canonicalCheck 89 p4_11_15 6 t4_11_15 = true := by decide +kernel
theorem nr4_11_15 : canonicalResiduals p4_11_15 6 t4_11_15 = [] := by decide +kernel
abbrev p4_11_16 := refine p4_11 (5,false) (some ⟨true,false,4⟩)
def t4_11_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 18 33 false (1),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 14 2 false (0),
.cycle 6 10 true (-1),
.cycle 12 42 true (-1),
.cycle 7 50 true (-1),
.cycle 8 8 true (-1),
.last 17 (5,true),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 14 2 false (0),
.cycle 11 15 false (1),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c4_11_16 : canonicalCheck 89 p4_11_16 6 t4_11_16 = true := by decide +kernel
theorem nr4_11_16 : canonicalResiduals p4_11_16 6 t4_11_16 = [] := by decide +kernel
abbrev p4_11_17 := refine p4_11 (5,false) (some ⟨true,false,5⟩)
def t4_11_17 : PartialAudit := .closed (.cycle 14 1 false (0))
theorem c4_11_17 : canonicalCheck 89 p4_11_17 6 t4_11_17 = true := by decide +kernel
theorem nr4_11_17 : canonicalResiduals p4_11_17 6 t4_11_17 = [] := by decide +kernel
abbrev p4_11_18 := refine p4_11 (5,false) (some ⟨true,true,0⟩)
def t4_11_18 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 15, 1, 64],[15, 1, 15, 15, 32, 64, 64],64⟩,
.cycle 8 14 false (1),
.cycle 19 1 false (-1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-1),
.last 27 (5,true),
.cycle 9 42 true (-1),
.cycle 12 34 true (-1),
.cycle 7 50 true (-1),
.cycle 18 1 false (0),
.last 20 (5,true),
.cycle 14 4 true (-1),
.cycle 15 14 false (2),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 15, 1, 64],[15, 1, 15, 15, 32, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 1, 1, 1, 64],[1, 1, 3, 1, 32, 64, 64],64⟩,
.cycle 18 1 false (-2),
.cycle 17 1 false (-1),
.cycle 14 4 false (1),
.cycle 9 42 true (-1),
.cycle 12 34 true (-1),
.cycle 7 50 true (-1),
.cycle 8 11 false (1),
.last 20 (5,true),
.cycle 11 8 true (-1)]))
theorem c4_11_18 : canonicalCheck 89 p4_11_18 6 t4_11_18 = true := by decide +kernel
theorem nr4_11_18 : canonicalResiduals p4_11_18 6 t4_11_18 = [] := by decide +kernel
abbrev p4_11_19 := refine p4_11 (5,false) (some ⟨true,true,1⟩)
def t4_11_19 : PartialAudit := .closed (.cycle 10 26 true (-1))
theorem c4_11_19 : canonicalCheck 89 p4_11_19 6 t4_11_19 = true := by decide +kernel
theorem nr4_11_19 : canonicalResiduals p4_11_19 6 t4_11_19 = [] := by decide +kernel
abbrev p4_11_20 := refine p4_11 (5,false) (some ⟨true,true,2⟩)
def t4_11_20 : PartialAudit := .closed (.cycle 15 16 true (0))
theorem c4_11_20 : canonicalCheck 89 p4_11_20 6 t4_11_20 = true := by decide +kernel
theorem nr4_11_20 : canonicalResiduals p4_11_20 6 t4_11_20 = [] := by decide +kernel
abbrev p4_11_21 := refine p4_11 (5,false) (some ⟨true,true,3⟩)
def t4_11_21 : PartialAudit := .closed (.cycle 5 10 true (-1))
theorem c4_11_21 : canonicalCheck 89 p4_11_21 6 t4_11_21 = true := by decide +kernel
theorem nr4_11_21 : canonicalResiduals p4_11_21 6 t4_11_21 = [] := by decide +kernel
abbrev p4_11_22 := refine p4_11 (5,false) (some ⟨true,true,4⟩)
def t4_11_22 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 22 (4,false),
.last 45 (4,false),
.cycle 8 12 true (-1),
.last 29 (4,false),
.last 17 (4,false),
.last 18 (4,false),
.last 45 (4,false),
.last 26 (4,false),
.last 18 (4,false),
.last 41 (4,false),
.last 19 (4,false),
.last 19 (4,false),
.last 25 (4,false),
.last 23 (4,false),
.last 27 (4,false),
.cycle 8 10 true (-1),
.last 17 (4,false),
.last 23 (4,false),
.last 19 (4,false),
.last 37 (4,false),
.last 20 (4,false),
.last 29 (4,false),
.last 19 (4,false),
.last 19 (4,false)]))
theorem c4_11_22 : canonicalCheck 89 p4_11_22 6 t4_11_22 = true := by decide +kernel
theorem nr4_11_22 : canonicalResiduals p4_11_22 6 t4_11_22 = [] := by decide +kernel
abbrev p4_11_23 := refine p4_11 (5,false) (some ⟨true,true,5⟩)
def t4_11_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 31 30 true (1),
.last 33 (4,false),
.last 17 (4,false),
.cycle 27 26 true (1),
.cycle 23 1 true (3),
.cycle 35 1 true (-3),
.cycle 0 26 true (-1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 26 22 true (1),
.last 18 (4,false),
.cycle 18 1 true (4),
.cycle 6 10 true (-1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 8 true (-1),
.last 18 (4,false),
.cycle 14 3 false (1),
.cycle 11 26 true (-1),
.last 29 (4,false),
.cycle 2 18 true (-1),
.last 19 (4,false),
.last 18 (4,false),
.cycle 18 1 true (4)]))
theorem c4_11_23 : canonicalCheck 89 p4_11_23 6 t4_11_23 = true := by decide +kernel
theorem nr4_11_23 : canonicalResiduals p4_11_23 6 t4_11_23 = [] := by decide +kernel
def k4_11 : Move → PartialAudit := byPartialMove [t4_11_00,t4_11_01,t4_11_02,t4_11_03,t4_11_04,t4_11_05,t4_11_06,t4_11_07,t4_11_08,t4_11_09,t4_11_10,t4_11_11,t4_11_12,t4_11_13,t4_11_14,t4_11_15,t4_11_16,t4_11_17,t4_11_18,t4_11_19,t4_11_20,t4_11_21,t4_11_22,t4_11_23]
def t4_11 : PartialAudit := .split 14 (5,false) k4_11
theorem q4_11 : zipQueryOK 89 p4_11 14 (5,false) = true := by decide
theorem ck4_11 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p4_11 (5,false) (some m)) (max 6 (m.next.val+1)) (k4_11 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_11_00
  · exact c4_11_06
  · exact c4_11_12
  · exact c4_11_18
  · exact c4_11_01
  · exact c4_11_07
  · exact c4_11_13
  · exact c4_11_19
  · exact c4_11_02
  · exact c4_11_08
  · exact c4_11_14
  · exact c4_11_20
  · exact c4_11_03
  · exact c4_11_09
  · exact c4_11_15
  · exact c4_11_21
  · exact c4_11_04
  · exact c4_11_10
  · exact c4_11_16
  · exact c4_11_22
  · exact c4_11_05
  · exact c4_11_11
  · exact c4_11_17
  · exact c4_11_23
theorem c4_11 : canonicalCheck 89 p4_11 6 t4_11 = true := by
  simp only [t4_11,canonicalCheck,q4_11,Bool.true_and]
  exact allMoves_of _ ck4_11
theorem nr4_11 : canonicalResiduals p4_11 6 t4_11 = [] := by
  unfold t4_11
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_11_00
  · exact nr4_11_06
  · exact nr4_11_12
  · exact nr4_11_18
  · exact nr4_11_01
  · exact nr4_11_07
  · exact nr4_11_13
  · exact nr4_11_19
  · exact nr4_11_02
  · exact nr4_11_08
  · exact nr4_11_14
  · exact nr4_11_20
  · exact nr4_11_03
  · exact nr4_11_09
  · exact nr4_11_15
  · exact nr4_11_21
  · exact nr4_11_04
  · exact nr4_11_10
  · exact nr4_11_16
  · exact nr4_11_22
  · exact nr4_11_05
  · exact nr4_11_11
  · exact nr4_11_17
  · exact nr4_11_23
abbrev p4_12 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,0⟩)
abbrev p4_12_00 := refine p4_12 (4,false) (some ⟨false,false,0⟩)
def t4_12_00 : PartialAudit := .closed (.cycle 16 12 false (2))
theorem c4_12_00 : canonicalCheck 89 p4_12_00 5 t4_12_00 = true := by decide +kernel
theorem nr4_12_00 : canonicalResiduals p4_12_00 5 t4_12_00 = [] := by decide +kernel
abbrev p4_12_01 := refine p4_12 (4,false) (some ⟨false,false,1⟩)
def t4_12_01 : PartialAudit := .closed (.cycle 8 20 false (2))
theorem c4_12_01 : canonicalCheck 89 p4_12_01 5 t4_12_01 = true := by decide +kernel
theorem nr4_12_01 : canonicalResiduals p4_12_01 5 t4_12_01 = [] := by decide +kernel
abbrev p4_12_02 := refine p4_12 (4,false) (some ⟨false,false,2⟩)
def t4_12_02 : PartialAudit := .closed (.cycle 25 1 false (-3))
theorem c4_12_02 : canonicalCheck 89 p4_12_02 5 t4_12_02 = true := by decide +kernel
theorem nr4_12_02 : canonicalResiduals p4_12_02 5 t4_12_02 = [] := by decide +kernel
abbrev p4_12_03 := refine p4_12 (4,false) (some ⟨false,false,3⟩)
def t4_12_03 : PartialAudit := .closed (.cycle 24 1 false (-4))
theorem c4_12_03 : canonicalCheck 89 p4_12_03 5 t4_12_03 = true := by decide +kernel
theorem nr4_12_03 : canonicalResiduals p4_12_03 5 t4_12_03 = [] := by decide +kernel
abbrev p4_12_04 := refine p4_12 (4,false) (some ⟨false,false,4⟩)
def t4_12_04 : PartialAudit := .closed (.cycle 23 1 false (-3))
theorem c4_12_04 : canonicalCheck 89 p4_12_04 5 t4_12_04 = true := by decide +kernel
theorem nr4_12_04 : canonicalResiduals p4_12_04 5 t4_12_04 = [] := by decide +kernel
abbrev p4_12_05 := refine p4_12 (4,false) (some ⟨false,false,5⟩)
def t4_12_05 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 0 25 false (3),
.cycle 8 21 false (2),
.cycle 26 1 false (-4),
.cycle 25 1 false (-5),
.cycle 23 2 false (-3),
.cycle 24 1 false (-4),
.cycle 18 75 false (3),
.cycle 18 83 false (3),
.cycle 26 1 false (-2),
.cycle 25 1 false (-3),
.cycle 23 2 true (-4),
.last 27 (5,true),
.cycle 11 20 false (2),
.cycle 34 20 false (0),
.cycle 11 22 false (2),
.cycle 25 1 false (-5),
.cycle 23 2 false (-3),
.cycle 24 1 false (-4),
.cycle 19 8 false (1),
.cycle 16 12 false (2),
.cycle 8 20 false (2),
.cycle 26 20 false (0),
.last 26 (5,true),
.last 27 (5,true)]))
theorem c4_12_05 : canonicalCheck 89 p4_12_05 6 t4_12_05 = true := by decide +kernel
theorem nr4_12_05 : canonicalResiduals p4_12_05 6 t4_12_05 = [] := by decide +kernel
abbrev p4_12_06 := refine p4_12 (4,false) (some ⟨false,true,0⟩)
def t4_12_06 : PartialAudit := .closed (.cycle 24 20 false (3))
theorem c4_12_06 : canonicalCheck 89 p4_12_06 5 t4_12_06 = true := by decide +kernel
theorem nr4_12_06 : canonicalResiduals p4_12_06 5 t4_12_06 = [] := by decide +kernel
abbrev p4_12_07 := refine p4_12 (4,false) (some ⟨false,true,1⟩)
def t4_12_07 : PartialAudit := .closed (.cycle 25 20 false (3))
theorem c4_12_07 : canonicalCheck 89 p4_12_07 5 t4_12_07 = true := by decide +kernel
theorem nr4_12_07 : canonicalResiduals p4_12_07 5 t4_12_07 = [] := by decide +kernel
abbrev p4_12_08 := refine p4_12 (4,false) (some ⟨false,true,2⟩)
def t4_12_08 : PartialAudit := .closed (.cycle 24 20 false (3))
theorem c4_12_08 : canonicalCheck 89 p4_12_08 5 t4_12_08 = true := by decide +kernel
theorem nr4_12_08 : canonicalResiduals p4_12_08 5 t4_12_08 = [] := by decide +kernel
abbrev p4_12_09 := refine p4_12 (4,false) (some ⟨false,true,3⟩)
def t4_12_09 : PartialAudit := .closed (.cycle 24 1 false (-2))
theorem c4_12_09 : canonicalCheck 89 p4_12_09 5 t4_12_09 = true := by decide +kernel
theorem nr4_12_09 : canonicalResiduals p4_12_09 5 t4_12_09 = [] := by decide +kernel
abbrev p4_12_10 := refine p4_12 (4,false) (some ⟨false,true,4⟩)
def t4_12_10 : PartialAudit := .closed (.cycle 26 20 false (3))
theorem c4_12_10 : canonicalCheck 89 p4_12_10 5 t4_12_10 = true := by decide +kernel
theorem nr4_12_10 : canonicalResiduals p4_12_10 5 t4_12_10 = [] := by decide +kernel
abbrev p4_12_11 := refine p4_12 (4,false) (some ⟨false,true,5⟩)
def t4_12_11 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 18 75 false (3),
.cycle 18 83 false (3),
.cycle 26 1 false (-2),
.cycle 25 1 false (-3),
.cycle 23 2 true (-3),
.cycle 24 1 false (-2),
.cycle 25 20 false (3),
.cycle 56 20 false (4),
.cycle 7 54 true (-3),
.cycle 25 20 false (3),
.cycle 26 20 false (3),
.last 25 (5,true),
.cycle 9 16 false (2),
.cycle 12 14 false (2),
.cycle 7 18 false (2),
.cycle 25 1 false (-3),
.last 26 (5,true),
.cycle 24 1 false (-2),
.cycle 21 4 true (-3),
.cycle 25 20 false (3),
.cycle 25 20 false (3),
.cycle 5 20 false (2),
.cycle 6 20 false (2),
.last 25 (5,true)]))
theorem c4_12_11 : canonicalCheck 89 p4_12_11 6 t4_12_11 = true := by decide +kernel
theorem nr4_12_11 : canonicalResiduals p4_12_11 6 t4_12_11 = [] := by decide +kernel
abbrev p4_12_12 := refine p4_12 (4,false) (some ⟨true,false,0⟩)
def t4_12_12 : PartialAudit := .closed (.cycle 14 10 false (2))
theorem c4_12_12 : canonicalCheck 89 p4_12_12 5 t4_12_12 = true := by decide +kernel
theorem nr4_12_12 : canonicalResiduals p4_12_12 5 t4_12_12 = [] := by decide +kernel
abbrev p4_12_13 := refine p4_12 (4,false) (some ⟨true,false,1⟩)
def t4_12_13 : PartialAudit := .closed (.cycle 11 22 false (2))
theorem c4_12_13 : canonicalCheck 89 p4_12_13 5 t4_12_13 = true := by decide +kernel
theorem nr4_12_13 : canonicalResiduals p4_12_13 5 t4_12_13 = [] := by decide +kernel
abbrev p4_12_14 := refine p4_12 (4,false) (some ⟨true,false,2⟩)
def t4_12_14 : PartialAudit := .closed (.cycle 14 12 false (2))
theorem c4_12_14 : canonicalCheck 89 p4_12_14 5 t4_12_14 = true := by decide +kernel
theorem nr4_12_14 : canonicalResiduals p4_12_14 5 t4_12_14 = [] := by decide +kernel
abbrev p4_12_15 := refine p4_12 (4,false) (some ⟨true,false,3⟩)
def t4_12_15 : PartialAudit := .closed (.cycle 24 1 false (-4))
theorem c4_12_15 : canonicalCheck 89 p4_12_15 5 t4_12_15 = true := by decide +kernel
theorem nr4_12_15 : canonicalResiduals p4_12_15 5 t4_12_15 = [] := by decide +kernel
abbrev p4_12_16 := refine p4_12 (4,false) (some ⟨true,false,4⟩)
def t4_12_16 : PartialAudit := .closed (.cycle 23 1 false (-3))
theorem c4_12_16 : canonicalCheck 89 p4_12_16 5 t4_12_16 = true := by decide +kernel
theorem nr4_12_16 : canonicalResiduals p4_12_16 5 t4_12_16 = [] := by decide +kernel
abbrev p4_12_17 := refine p4_12 (4,false) (some ⟨true,false,5⟩)
def t4_12_17 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 18 27 false (2),
.cycle 11 24 false (2),
.cycle 26 1 false (-4),
.cycle 25 1 false (-5),
.cycle 23 2 false (-3),
.cycle 24 1 false (-4),
.cycle 14 14 false (2),
.cycle 18 79 false (3),
.cycle 22 3 false (-2),
.cycle 14 12 false (2),
.cycle 13 12 false (2),
.last 25 (5,true),
.cycle 25 20 false (0),
.cycle 26 20 false (0),
.cycle 25 20 false (0),
.cycle 25 1 false (-5),
.cycle 23 2 false (-3),
.cycle 24 1 false (-4),
.cycle 21 4 false (-1),
.cycle 15 10 false (2),
.cycle 11 22 false (2),
.cycle 26 20 false (0),
.cycle 25 20 false (0),
.last 25 (5,true)]))
theorem c4_12_17 : canonicalCheck 89 p4_12_17 6 t4_12_17 = true := by decide +kernel
theorem nr4_12_17 : canonicalResiduals p4_12_17 6 t4_12_17 = [] := by decide +kernel
abbrev p4_12_18 := refine p4_12 (4,false) (some ⟨true,true,0⟩)
def t4_12_18 : PartialAudit := .closed (.cycle 18 75 false (3))
theorem c4_12_18 : canonicalCheck 89 p4_12_18 5 t4_12_18 = true := by decide +kernel
theorem nr4_12_18 : canonicalResiduals p4_12_18 5 t4_12_18 = [] := by decide +kernel
abbrev p4_12_19 := refine p4_12 (4,false) (some ⟨true,true,1⟩)
def t4_12_19 : PartialAudit := .closed (.cycle 18 71 false (3))
theorem c4_12_19 : canonicalCheck 89 p4_12_19 5 t4_12_19 = true := by decide +kernel
theorem nr4_12_19 : canonicalResiduals p4_12_19 5 t4_12_19 = [] := by decide +kernel
abbrev p4_12_20 := refine p4_12 (4,false) (some ⟨true,true,2⟩)
def t4_12_20 : PartialAudit := .closed (.cycle 18 79 false (3))
theorem c4_12_20 : canonicalCheck 89 p4_12_20 5 t4_12_20 = true := by decide +kernel
theorem nr4_12_20 : canonicalResiduals p4_12_20 5 t4_12_20 = [] := by decide +kernel
abbrev p4_12_21 := refine p4_12 (4,false) (some ⟨true,true,3⟩)
def t4_12_21 : PartialAudit := .closed (.cycle 8 17 false (2))
theorem c4_12_21 : canonicalCheck 89 p4_12_21 5 t4_12_21 = true := by decide +kernel
theorem nr4_12_21 : canonicalResiduals p4_12_21 5 t4_12_21 = [] := by decide +kernel
abbrev p4_12_22 := refine p4_12 (4,false) (some ⟨true,true,4⟩)
def t4_12_22 : PartialAudit := .closed (.cycle 20 5 false (0))
theorem c4_12_22 : canonicalCheck 89 p4_12_22 5 t4_12_22 = true := by decide +kernel
theorem nr4_12_22 : canonicalResiduals p4_12_22 5 t4_12_22 = [] := by decide +kernel
abbrev p4_12_23 := refine p4_12 (4,false) (some ⟨true,true,5⟩)
def t4_12_23 : PartialAudit := .closed (.split 24 (5,false) (byMove [
.cycle 14 14 false (2),
.cycle 18 79 false (3),
.cycle 22 3 false (-2),
.cycle 14 12 false (2),
.cycle 13 12 false (2),
.last 25 (5,true),
.cycle 18 83 false (3),
.cycle 70 20 false (2),
.cycle 80 20 false (2),
.cycle 18 79 false (3),
.cycle 18 79 false (3),
.last 25 (5,true),
.cycle 6 19 false (2),
.cycle 21 5 false (-1),
.cycle 22 3 false (-2),
.cycle 8 17 false (2),
.cycle 9 17 false (2),
.last 25 (5,true),
.cycle 11 14 false (2),
.cycle 18 75 false (3),
.cycle 18 71 false (3),
.cycle 21 5 false (-1),
.cycle 20 5 false (0),
.last 25 (5,true)]))
theorem c4_12_23 : canonicalCheck 89 p4_12_23 6 t4_12_23 = true := by decide +kernel
theorem nr4_12_23 : canonicalResiduals p4_12_23 6 t4_12_23 = [] := by decide +kernel
def k4_12 : Move → PartialAudit := byPartialMove [t4_12_00,t4_12_01,t4_12_02,t4_12_03,t4_12_04,t4_12_05,t4_12_06,t4_12_07,t4_12_08,t4_12_09,t4_12_10,t4_12_11,t4_12_12,t4_12_13,t4_12_14,t4_12_15,t4_12_16,t4_12_17,t4_12_18,t4_12_19,t4_12_20,t4_12_21,t4_12_22,t4_12_23]
def t4_12 : PartialAudit := .split 23 (4,false) k4_12
theorem q4_12 : zipQueryOK 89 p4_12 23 (4,false) = true := by decide
theorem ck4_12 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p4_12 (4,false) (some m)) (max 5 (m.next.val+1)) (k4_12 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_12_00
  · exact c4_12_06
  · exact c4_12_12
  · exact c4_12_18
  · exact c4_12_01
  · exact c4_12_07
  · exact c4_12_13
  · exact c4_12_19
  · exact c4_12_02
  · exact c4_12_08
  · exact c4_12_14
  · exact c4_12_20
  · exact c4_12_03
  · exact c4_12_09
  · exact c4_12_15
  · exact c4_12_21
  · exact c4_12_04
  · exact c4_12_10
  · exact c4_12_16
  · exact c4_12_22
  · exact c4_12_05
  · exact c4_12_11
  · exact c4_12_17
  · exact c4_12_23
theorem c4_12 : canonicalCheck 89 p4_12 5 t4_12 = true := by
  simp only [t4_12,canonicalCheck,q4_12,Bool.true_and]
  exact allMoves_of _ ck4_12
theorem nr4_12 : canonicalResiduals p4_12 5 t4_12 = [] := by
  unfold t4_12
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_12_00
  · exact nr4_12_06
  · exact nr4_12_12
  · exact nr4_12_18
  · exact nr4_12_01
  · exact nr4_12_07
  · exact nr4_12_13
  · exact nr4_12_19
  · exact nr4_12_02
  · exact nr4_12_08
  · exact nr4_12_14
  · exact nr4_12_20
  · exact nr4_12_03
  · exact nr4_12_09
  · exact nr4_12_15
  · exact nr4_12_21
  · exact nr4_12_04
  · exact nr4_12_10
  · exact nr4_12_16
  · exact nr4_12_22
  · exact nr4_12_05
  · exact nr4_12_11
  · exact nr4_12_17
  · exact nr4_12_23
abbrev p4_13 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,1⟩)
def t4_13 : PartialAudit := .closed (.cycle 12 3 false (0))
theorem c4_13 : canonicalCheck 89 p4_13 5 t4_13 = true := by decide +kernel
theorem nr4_13 : canonicalResiduals p4_13 5 t4_13 = [] := by decide +kernel
abbrev p4_14 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,2⟩)
def t4_14 : PartialAudit := .closed (.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 16777216, 524288, 1048576, 32768, 17039360, 16777216, 16777216, 8192, 16384, 32768, 17043520, 16777216, 16777216, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 16777216, 262144, 262144, 16777216, 16777216, 262144, 128, 262144, 16777216, 16777216, 16781376, 4096, 17309696, 16781376, 16781376, 16777216, 262144, 64, 16777216, 16777216, 262144, 16777216, 16777216],30146418⟩)
theorem c4_14 : canonicalCheck 89 p4_14 5 t4_14 = true := by decide +kernel
theorem nr4_14 : canonicalResiduals p4_14 5 t4_14 = [] := by decide +kernel
abbrev p4_15 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨true,false,3⟩)
def t4_15 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_15 : canonicalCheck 89 p4_15 5 t4_15 = true := by decide +kernel
theorem nr4_15 : canonicalResiduals p4_15 5 t4_15 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
