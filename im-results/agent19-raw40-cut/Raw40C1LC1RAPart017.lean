import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p16_17 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,false,5⟩)
abbrev p16_17_00 := refine p16_17 (5,false) (some ⟨false,false,0⟩)
def t16_17_00 : PartialAudit := .closed (.split 19 (5,true) (byMove [
.cycle 15 5 false (-1),
.cycle 17 9 false (-1),
.cycle 21 1 false (-3),
.cycle 20 1 false (-4),
.last 20 (4,false),
.cycle 0 33 false (3),
.cycle 6 14 false (1),
.last 23 (4,false),
.last 21 (4,false),
.cycle 8 12 false (1),
.cycle 13 7 false (-1),
.cycle 0 27 true (-3),
.cycle 9 11 false (1),
.cycle 12 9 false (0),
.cycle 7 13 false (1),
.cycle 20 1 false (-4),
.last 20 (4,false),
.cycle 14 6 false (-1),
.last 22 (4,false),
.cycle 10 10 false (1),
.cycle 12 8 false (0),
.cycle 5 15 false (1),
.cycle 18 2 true (-3),
.cycle 22 8 true (0)]))
theorem c16_17_00 : canonicalCheck 89 p16_17_00 6 t16_17_00 = true := by decide +kernel
theorem nr16_17_00 : canonicalResiduals p16_17_00 6 t16_17_00 = [] := by decide +kernel
abbrev p16_17_01 := refine p16_17 (5,false) (some ⟨false,false,1⟩)
def t16_17_01 : PartialAudit := .closed (.split 23 (5,true) (byMove [
.cycle 21 5 false (-1),
.cycle 15 9 false (0),
.cycle 25 1 false (-3),
.cycle 24 1 false (-4),
.last 24 (4,false),
.cycle 8 21 false (1),
.cycle 6 18 false (1),
.last 27 (4,false),
.last 25 (4,false),
.cycle 8 16 false (1),
.cycle 13 11 false (0),
.cycle 24 26 true (-2),
.cycle 9 15 false (1),
.cycle 12 13 false (0),
.cycle 7 17 false (1),
.cycle 24 1 false (-4),
.last 24 (4,false),
.cycle 14 10 false (0),
.last 26 (4,false),
.cycle 10 14 false (1),
.cycle 12 12 false (0),
.cycle 5 19 false (1),
.cycle 22 2 true (-3),
.cycle 20 18 true (-3)]))
theorem c16_17_01 : canonicalCheck 89 p16_17_01 6 t16_17_01 = true := by decide +kernel
theorem nr16_17_01 : canonicalResiduals p16_17_01 6 t16_17_01 = [] := by decide +kernel
abbrev p16_17_02 := refine p16_17 (5,false) (some ⟨false,false,2⟩)
def t16_17_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_17_02 : canonicalCheck 89 p16_17_02 6 t16_17_02 = true := by decide +kernel
theorem nr16_17_02 : canonicalResiduals p16_17_02 6 t16_17_02 = [] := by decide +kernel
abbrev p16_17_03 := refine p16_17 (5,false) (some ⟨false,false,3⟩)
def t16_17_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_17_03 : canonicalCheck 89 p16_17_03 6 t16_17_03 = true := by decide +kernel
theorem nr16_17_03 : canonicalResiduals p16_17_03 6 t16_17_03 = [] := by decide +kernel
abbrev p16_17_04 := refine p16_17 (5,false) (some ⟨false,false,4⟩)
def t16_17_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 25 (5,true),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.cycle 13 4 true (-3),
.cycle 14 2 true (-3),
.last 23 (5,true),
.cycle 12 5 false (0),
.last 25 (5,true),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 21 (5,true),
.last 19 (5,true),
.last 23 (5,true),
.cycle 8 9 false (1),
.last 18 (5,true),
.cycle 13 4 false (-1)]))
theorem c16_17_04 : canonicalCheck 89 p16_17_04 6 t16_17_04 = true := by decide +kernel
theorem nr16_17_04 : canonicalResiduals p16_17_04 6 t16_17_04 = [] := by decide +kernel
abbrev p16_17_05 := refine p16_17 (5,false) (some ⟨false,false,5⟩)
def t16_17_05 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_17_05 : canonicalCheck 89 p16_17_05 6 t16_17_05 = true := by decide +kernel
theorem nr16_17_05 : canonicalResiduals p16_17_05 6 t16_17_05 = [] := by decide +kernel
abbrev p16_17_06 := refine p16_17 (5,false) (some ⟨false,true,0⟩)
def t16_17_06 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c16_17_06 : canonicalCheck 89 p16_17_06 6 t16_17_06 = true := by decide +kernel
theorem nr16_17_06 : canonicalResiduals p16_17_06 6 t16_17_06 = [] := by decide +kernel
abbrev p16_17_07 := refine p16_17 (5,false) (some ⟨false,true,1⟩)
def t16_17_07 : PartialAudit := .closed (.split 18 (4,false) (byMove [
.last 23 (5,true),
.last 27 (5,true),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.cycle 12 9 false (0),
.cycle 6 13 false (1),
.cycle 15 4 true (-2),
.cycle 17 2 true (-2),
.cycle 8 11 false (1),
.cycle 13 6 true (-2),
.last 19 (5,true),
.cycle 9 10 false (1),
.cycle 12 8 false (0),
.cycle 7 12 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-2),
.cycle 14 5 false (0),
.cycle 16 3 false (0),
.cycle 10 9 false (1),
.cycle 12 7 false (0),
.cycle 5 14 false (1),
.last 20 (5,true),
.last 19 (5,true)]))
theorem c16_17_07 : canonicalCheck 89 p16_17_07 6 t16_17_07 = true := by decide +kernel
theorem nr16_17_07 : canonicalResiduals p16_17_07 6 t16_17_07 = [] := by decide +kernel
abbrev p16_17_08 := refine p16_17 (5,false) (some ⟨false,true,2⟩)
def t16_17_08 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.last 21 (5,true),
.last 25 (5,true),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 7 11 false (1),
.cycle 6 11 false (1),
.cycle 15 4 true (-2),
.cycle 15 2 true (-2),
.cycle 8 9 false (1),
.cycle 13 4 true (-2),
.last 17 (5,true),
.cycle 9 8 false (1),
.cycle 12 6 false (0),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-2),
.cycle 14 3 false (-1),
.cycle 15 3 false (-1),
.cycle 10 7 false (1),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.last 18 (5,true),
.last 17 (5,true)]))
theorem c16_17_08 : canonicalCheck 89 p16_17_08 6 t16_17_08 = true := by decide +kernel
theorem nr16_17_08 : canonicalResiduals p16_17_08 6 t16_17_08 = [] := by decide +kernel
abbrev p16_17_09 := refine p16_17 (5,false) (some ⟨false,true,3⟩)
def t16_17_09 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c16_17_09 : canonicalCheck 89 p16_17_09 6 t16_17_09 = true := by decide +kernel
theorem nr16_17_09 : canonicalResiduals p16_17_09 6 t16_17_09 = [] := by decide +kernel
abbrev p16_17_10 := refine p16_17 (5,false) (some ⟨false,true,4⟩)
def t16_17_10 : PartialAudit := .closed (.cycle 13 2 true (-2))
theorem c16_17_10 : canonicalCheck 89 p16_17_10 6 t16_17_10 = true := by decide +kernel
theorem nr16_17_10 : canonicalResiduals p16_17_10 6 t16_17_10 = [] := by decide +kernel
abbrev p16_17_11 := refine p16_17 (5,false) (some ⟨false,true,5⟩)
def t16_17_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 15 5 false (0),
.cycle 15 9 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 28 1 true (2),
.cycle 6 10 true (-2),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 8 true (-2),
.last 28 (4,false),
.cycle 20 1 true (4),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 14 2 true (-2),
.last 18 (4,false),
.cycle 10 6 true (-2),
.cycle 12 4 true (-2),
.cycle 5 11 false (1),
.cycle 15 2 true (-1),
.cycle 20 1 true (4)]))
theorem c16_17_11 : canonicalCheck 89 p16_17_11 6 t16_17_11 = true := by decide +kernel
theorem nr16_17_11 : canonicalResiduals p16_17_11 6 t16_17_11 = [] := by decide +kernel
abbrev p16_17_12 := refine p16_17 (5,false) (some ⟨true,false,0⟩)
def t16_17_12 : PartialAudit := .closed (.cycle 9 6 false (1))
theorem c16_17_12 : canonicalCheck 89 p16_17_12 6 t16_17_12 = true := by decide +kernel
theorem nr16_17_12 : canonicalResiduals p16_17_12 6 t16_17_12 = [] := by decide +kernel
abbrev p16_17_13 := refine p16_17 (5,false) (some ⟨true,false,1⟩)
def t16_17_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c16_17_13 : canonicalCheck 89 p16_17_13 6 t16_17_13 = true := by decide +kernel
theorem nr16_17_13 : canonicalResiduals p16_17_13 6 t16_17_13 = [] := by decide +kernel
abbrev p16_17_14 := refine p16_17 (5,false) (some ⟨true,false,2⟩)
def t16_17_14 : PartialAudit := .closed (.cycle 7 8 false (1))
theorem c16_17_14 : canonicalCheck 89 p16_17_14 6 t16_17_14 = true := by decide +kernel
theorem nr16_17_14 : canonicalResiduals p16_17_14 6 t16_17_14 = [] := by decide +kernel
abbrev p16_17_15 := refine p16_17 (5,false) (some ⟨true,false,3⟩)
def t16_17_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_17_15 : canonicalCheck 89 p16_17_15 6 t16_17_15 = true := by decide +kernel
theorem nr16_17_15 : canonicalResiduals p16_17_15 6 t16_17_15 = [] := by decide +kernel
abbrev p16_17_16 := refine p16_17 (5,false) (some ⟨true,false,4⟩)
def t16_17_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 20 (5,true),
.last 24 (5,true),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.cycle 6 10 false (1),
.cycle 15 4 true (-3),
.cycle 15 2 true (-3),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.cycle 15 3 false (-2),
.cycle 10 6 false (1),
.cycle 12 4 false (0),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c16_17_16 : canonicalCheck 89 p16_17_16 6 t16_17_16 = true := by decide +kernel
theorem nr16_17_16 : canonicalResiduals p16_17_16 6 t16_17_16 = [] := by decide +kernel
abbrev p16_17_17 := refine p16_17 (5,false) (some ⟨true,false,5⟩)
def t16_17_17 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_17_17 : canonicalCheck 89 p16_17_17 6 t16_17_17 = true := by decide +kernel
theorem nr16_17_17 : canonicalResiduals p16_17_17 6 t16_17_17 = [] := by decide +kernel
abbrev p16_17_18 := refine p16_17 (5,false) (some ⟨true,true,0⟩)
def t16_17_18 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.last 22 (5,true),
.last 26 (5,true),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.last 24 (5,true),
.cycle 6 12 false (1),
.cycle 15 4 true (-3),
.cycle 16 2 true (-3),
.cycle 8 10 false (1),
.cycle 13 5 false (-1),
.last 18 (5,true),
.cycle 9 9 false (1),
.cycle 12 7 false (0),
.cycle 7 11 false (1),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 14 4 false (-1),
.cycle 15 3 false (-1),
.cycle 10 8 false (1),
.cycle 12 6 false (0),
.cycle 5 13 false (1),
.last 19 (5,true),
.last 18 (5,true)]))
theorem c16_17_18 : canonicalCheck 89 p16_17_18 6 t16_17_18 = true := by decide +kernel
theorem nr16_17_18 : canonicalResiduals p16_17_18 6 t16_17_18 = [] := by decide +kernel
abbrev p16_17_19 := refine p16_17 (5,false) (some ⟨true,true,1⟩)
def t16_17_19 : PartialAudit := .closed (.cycle 10 5 false (1))
theorem c16_17_19 : canonicalCheck 89 p16_17_19 6 t16_17_19 = true := by decide +kernel
theorem nr16_17_19 : canonicalResiduals p16_17_19 6 t16_17_19 = [] := by decide +kernel
abbrev p16_17_20 := refine p16_17 (5,false) (some ⟨true,true,2⟩)
def t16_17_20 : PartialAudit := .closed (.cycle 12 3 false (0))
theorem c16_17_20 : canonicalCheck 89 p16_17_20 6 t16_17_20 = true := by decide +kernel
theorem nr16_17_20 : canonicalResiduals p16_17_20 6 t16_17_20 = [] := by decide +kernel
abbrev p16_17_21 := refine p16_17 (5,false) (some ⟨true,true,3⟩)
def t16_17_21 : PartialAudit := .closed (.cycle 5 10 false (1))
theorem c16_17_21 : canonicalCheck 89 p16_17_21 6 t16_17_21 = true := by decide +kernel
theorem nr16_17_21 : canonicalResiduals p16_17_21 6 t16_17_21 = [] := by decide +kernel
abbrev p16_17_22 := refine p16_17 (5,false) (some ⟨true,true,4⟩)
def t16_17_22 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.cycle 15 5 false (-1),
.cycle 15 9 false (0),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.last 18 (4,false),
.cycle 6 11 false (1),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 9 false (1),
.cycle 13 4 true (-2),
.last 23 (4,false),
.cycle 9 8 false (1),
.cycle 12 6 false (0),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 14 3 false (-1),
.last 19 (4,false),
.cycle 10 7 false (1),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.cycle 15 2 true (-2),
.last 23 (4,false)]))
theorem c16_17_22 : canonicalCheck 89 p16_17_22 6 t16_17_22 = true := by decide +kernel
theorem nr16_17_22 : canonicalResiduals p16_17_22 6 t16_17_22 = [] := by decide +kernel
abbrev p16_17_23 := refine p16_17 (5,false) (some ⟨true,true,5⟩)
def t16_17_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 15 11 false (1),
.cycle 17 9 false (1),
.last 17 (4,false),
.cycle 15 9 false (1),
.cycle 13 3 false (-1),
.cycle 69 1 true (-7),
.cycle 6 19 false (1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 15 false (1),
.last 28 (4,false),
.cycle 20 1 true (4),
.cycle 6 10 false (1),
.last 19 (4,false),
.last 17 (4,false),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.cycle 14 3 false (-1),
.cycle 11 5 false (1),
.cycle 10 11 false (1),
.cycle 12 7 false (0),
.last 19 (4,false),
.cycle 15 2 true (-1),
.cycle 20 1 true (4)]))
theorem c16_17_23 : canonicalCheck 89 p16_17_23 6 t16_17_23 = true := by decide +kernel
theorem nr16_17_23 : canonicalResiduals p16_17_23 6 t16_17_23 = [] := by decide +kernel
def k16_17 : Move → PartialAudit := byPartialMove [t16_17_00,t16_17_01,t16_17_02,t16_17_03,t16_17_04,t16_17_05,t16_17_06,t16_17_07,t16_17_08,t16_17_09,t16_17_10,t16_17_11,t16_17_12,t16_17_13,t16_17_14,t16_17_15,t16_17_16,t16_17_17,t16_17_18,t16_17_19,t16_17_20,t16_17_21,t16_17_22,t16_17_23]
def t16_17 : PartialAudit := .split 14 (5,false) k16_17
theorem q16_17 : zipQueryOK 89 p16_17 14 (5,false) = true := by decide
theorem ck16_17 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p16_17 (5,false) (some m)) (max 6 (m.next.val+1)) (k16_17 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_17_00
  · exact c16_17_06
  · exact c16_17_12
  · exact c16_17_18
  · exact c16_17_01
  · exact c16_17_07
  · exact c16_17_13
  · exact c16_17_19
  · exact c16_17_02
  · exact c16_17_08
  · exact c16_17_14
  · exact c16_17_20
  · exact c16_17_03
  · exact c16_17_09
  · exact c16_17_15
  · exact c16_17_21
  · exact c16_17_04
  · exact c16_17_10
  · exact c16_17_16
  · exact c16_17_22
  · exact c16_17_05
  · exact c16_17_11
  · exact c16_17_17
  · exact c16_17_23
theorem c16_17 : canonicalCheck 89 p16_17 6 t16_17 = true := by
  simp only [t16_17,canonicalCheck,q16_17,Bool.true_and]
  exact allMoves_of _ ck16_17
theorem nr16_17 : canonicalResiduals p16_17 6 t16_17 = [] := by
  unfold t16_17
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_17_00
  · exact nr16_17_06
  · exact nr16_17_12
  · exact nr16_17_18
  · exact nr16_17_01
  · exact nr16_17_07
  · exact nr16_17_13
  · exact nr16_17_19
  · exact nr16_17_02
  · exact nr16_17_08
  · exact nr16_17_14
  · exact nr16_17_20
  · exact nr16_17_03
  · exact nr16_17_09
  · exact nr16_17_15
  · exact nr16_17_21
  · exact nr16_17_04
  · exact nr16_17_10
  · exact nr16_17_16
  · exact nr16_17_22
  · exact nr16_17_05
  · exact nr16_17_11
  · exact nr16_17_17
  · exact nr16_17_23
abbrev p16_18 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,true,0⟩)
abbrev p16_18_00 := refine p16_18 (4,false) (some ⟨false,false,0⟩)
def t16_18_00 : PartialAudit := .closed (.cycle 11 10 false (1))
theorem c16_18_00 : canonicalCheck 89 p16_18_00 5 t16_18_00 = true := by decide +kernel
theorem nr16_18_00 : canonicalResiduals p16_18_00 5 t16_18_00 = [] := by decide +kernel
abbrev p16_18_01 := refine p16_18 (4,false) (some ⟨false,false,1⟩)
def t16_18_01 : PartialAudit := .closed (.cycle 11 14 false (1))
theorem c16_18_01 : canonicalCheck 89 p16_18_01 5 t16_18_01 = true := by decide +kernel
theorem nr16_18_01 : canonicalResiduals p16_18_01 5 t16_18_01 = [] := by decide +kernel
abbrev p16_18_02 := refine p16_18 (4,false) (some ⟨false,false,2⟩)
def t16_18_02 : PartialAudit := .closed (.cycle 18 1 false (-2))
theorem c16_18_02 : canonicalCheck 89 p16_18_02 5 t16_18_02 = true := by decide +kernel
theorem nr16_18_02 : canonicalResiduals p16_18_02 5 t16_18_02 = [] := by decide +kernel
abbrev p16_18_03 := refine p16_18 (4,false) (some ⟨false,false,3⟩)
def t16_18_03 : PartialAudit := .closed (.cycle 17 1 false (-3))
theorem c16_18_03 : canonicalCheck 89 p16_18_03 5 t16_18_03 = true := by decide +kernel
theorem nr16_18_03 : canonicalResiduals p16_18_03 5 t16_18_03 = [] := by decide +kernel
abbrev p16_18_04 := refine p16_18 (4,false) (some ⟨false,false,4⟩)
def t16_18_04 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_18_04 : canonicalCheck 89 p16_18_04 5 t16_18_04 = true := by decide +kernel
theorem nr16_18_04 : canonicalResiduals p16_18_04 5 t16_18_04 = [] := by decide +kernel
abbrev p16_18_05 := refine p16_18 (4,false) (some ⟨false,false,5⟩)
def t16_18_05 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 11 19 false (1),
.cycle 8 14 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 9 9 false (1),
.cycle 12 7 false (0),
.cycle 7 11 false (1),
.cycle 18 1 false (-2),
.cycle 16 2 true (-3),
.last 19 (5,true),
.cycle 11 17 false (1),
.cycle 12 7 false (0),
.cycle 11 19 false (1),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 11 12 false (1),
.cycle 11 10 false (1),
.cycle 11 14 false (1),
.cycle 8 11 false (1),
.last 19 (5,true),
.last 19 (5,true)]))
theorem c16_18_05 : canonicalCheck 89 p16_18_05 6 t16_18_05 = true := by decide +kernel
theorem nr16_18_05 : canonicalResiduals p16_18_05 6 t16_18_05 = [] := by decide +kernel
abbrev p16_18_06 := refine p16_18 (4,false) (some ⟨false,true,0⟩)
def t16_18_06 : PartialAudit := .closed (.cycle 6 11 false (1))
theorem c16_18_06 : canonicalCheck 89 p16_18_06 5 t16_18_06 = true := by decide +kernel
theorem nr16_18_06 : canonicalResiduals p16_18_06 5 t16_18_06 = [] := by decide +kernel
abbrev p16_18_07 := refine p16_18 (4,false) (some ⟨false,true,1⟩)
def t16_18_07 : PartialAudit := .closed (.cycle 14 4 true (-2))
theorem c16_18_07 : canonicalCheck 89 p16_18_07 5 t16_18_07 = true := by decide +kernel
theorem nr16_18_07 : canonicalResiduals p16_18_07 5 t16_18_07 = [] := by decide +kernel
abbrev p16_18_08 := refine p16_18 (4,false) (some ⟨false,true,2⟩)
def t16_18_08 : PartialAudit := .closed (.cycle 15 2 true (-2))
theorem c16_18_08 : canonicalCheck 89 p16_18_08 5 t16_18_08 = true := by decide +kernel
theorem nr16_18_08 : canonicalResiduals p16_18_08 5 t16_18_08 = [] := by decide +kernel
abbrev p16_18_09 := refine p16_18 (4,false) (some ⟨false,true,3⟩)
def t16_18_09 : PartialAudit := .closed (.cycle 8 9 false (1))
theorem c16_18_09 : canonicalCheck 89 p16_18_09 5 t16_18_09 = true := by decide +kernel
theorem nr16_18_09 : canonicalResiduals p16_18_09 5 t16_18_09 = [] := by decide +kernel
abbrev p16_18_10 := refine p16_18 (4,false) (some ⟨false,true,4⟩)
def t16_18_10 : PartialAudit := .closed (.cycle 13 4 true (-2))
theorem c16_18_10 : canonicalCheck 89 p16_18_10 5 t16_18_10 = true := by decide +kernel
theorem nr16_18_10 : canonicalResiduals p16_18_10 5 t16_18_10 = [] := by decide +kernel
abbrev p16_18_11 := refine p16_18 (4,false) (some ⟨false,true,5⟩)
def t16_18_11 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 11 11 false (1),
.cycle 11 15 false (1),
.cycle 19 1 false (-1),
.cycle 18 1 false (-2),
.last 19 (5,false),
.last 18 (5,false),
.cycle 6 12 true (-2),
.cycle 14 26 true (-2),
.cycle 31 1 false (5),
.cycle 8 10 true (-2),
.cycle 14 26 true (-2),
.last 22 (5,false),
.cycle 9 9 false (1),
.cycle 12 7 false (0),
.cycle 7 11 false (1),
.cycle 18 1 false (-2),
.cycle 16 2 true (-2),
.last 18 (5,false),
.cycle 14 4 true (-2),
.cycle 10 8 true (-2),
.cycle 12 6 true (-2),
.cycle 5 13 false (1),
.cycle 11 8 true (-2),
.last 22 (5,false)]))
theorem c16_18_11 : canonicalCheck 89 p16_18_11 6 t16_18_11 = true := by decide +kernel
theorem nr16_18_11 : canonicalResiduals p16_18_11 6 t16_18_11 = [] := by decide +kernel
abbrev p16_18_12 := refine p16_18 (4,false) (some ⟨true,false,0⟩)
def t16_18_12 : PartialAudit := .closed (.cycle 9 8 false (1))
theorem c16_18_12 : canonicalCheck 89 p16_18_12 5 t16_18_12 = true := by decide +kernel
theorem nr16_18_12 : canonicalResiduals p16_18_12 5 t16_18_12 = [] := by decide +kernel
abbrev p16_18_13 := refine p16_18 (4,false) (some ⟨true,false,1⟩)
def t16_18_13 : PartialAudit := .closed (.cycle 12 6 false (0))
theorem c16_18_13 : canonicalCheck 89 p16_18_13 5 t16_18_13 = true := by decide +kernel
theorem nr16_18_13 : canonicalResiduals p16_18_13 5 t16_18_13 = [] := by decide +kernel
abbrev p16_18_14 := refine p16_18 (4,false) (some ⟨true,false,2⟩)
def t16_18_14 : PartialAudit := .closed (.cycle 7 10 false (1))
theorem c16_18_14 : canonicalCheck 89 p16_18_14 5 t16_18_14 = true := by decide +kernel
theorem nr16_18_14 : canonicalResiduals p16_18_14 5 t16_18_14 = [] := by decide +kernel
abbrev p16_18_15 := refine p16_18 (4,false) (some ⟨true,false,3⟩)
def t16_18_15 : PartialAudit := .closed (.cycle 17 1 false (-3))
theorem c16_18_15 : canonicalCheck 89 p16_18_15 5 t16_18_15 = true := by decide +kernel
theorem nr16_18_15 : canonicalResiduals p16_18_15 5 t16_18_15 = [] := by decide +kernel
abbrev p16_18_16 := refine p16_18 (4,false) (some ⟨true,false,4⟩)
def t16_18_16 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_18_16 : canonicalCheck 89 p16_18_16 5 t16_18_16 = true := by decide +kernel
theorem nr16_18_16 : canonicalResiduals p16_18_16 5 t16_18_16 = [] := by decide +kernel
abbrev p16_18_17 := refine p16_18 (4,false) (some ⟨true,false,5⟩)
def t16_18_17 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 11 11 false (1),
.cycle 11 15 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 6 12 false (1),
.cycle 14 5 false (0),
.cycle 15 3 false (-1),
.cycle 8 10 false (1),
.cycle 13 5 false (0),
.last 18 (5,true),
.cycle 9 9 false (1),
.cycle 12 7 false (0),
.cycle 7 11 false (1),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 14 4 false (0),
.cycle 10 8 false (1),
.cycle 12 6 false (0),
.cycle 5 13 false (1),
.cycle 11 8 false (1),
.last 18 (5,true)]))
theorem c16_18_17 : canonicalCheck 89 p16_18_17 6 t16_18_17 = true := by decide +kernel
theorem nr16_18_17 : canonicalResiduals p16_18_17 6 t16_18_17 = [] := by decide +kernel
abbrev p16_18_18 := refine p16_18 (4,false) (some ⟨true,true,0⟩)
def t16_18_18 : PartialAudit := .closed (.cycle 14 3 false (0))
theorem c16_18_18 : canonicalCheck 89 p16_18_18 5 t16_18_18 = true := by decide +kernel
theorem nr16_18_18 : canonicalResiduals p16_18_18 5 t16_18_18 = [] := by decide +kernel
abbrev p16_18_19 := refine p16_18 (4,false) (some ⟨true,true,1⟩)
def t16_18_19 : PartialAudit := .closed (.cycle 10 7 false (1))
theorem c16_18_19 : canonicalCheck 89 p16_18_19 5 t16_18_19 = true := by decide +kernel
theorem nr16_18_19 : canonicalResiduals p16_18_19 5 t16_18_19 = [] := by decide +kernel
abbrev p16_18_20 := refine p16_18 (4,false) (some ⟨true,true,2⟩)
def t16_18_20 : PartialAudit := .closed (.cycle 12 5 false (0))
theorem c16_18_20 : canonicalCheck 89 p16_18_20 5 t16_18_20 = true := by decide +kernel
theorem nr16_18_20 : canonicalResiduals p16_18_20 5 t16_18_20 = [] := by decide +kernel
abbrev p16_18_21 := refine p16_18 (4,false) (some ⟨true,true,3⟩)
def t16_18_21 : PartialAudit := .closed (.cycle 5 12 false (1))
theorem c16_18_21 : canonicalCheck 89 p16_18_21 5 t16_18_21 = true := by decide +kernel
theorem nr16_18_21 : canonicalResiduals p16_18_21 5 t16_18_21 = [] := by decide +kernel
abbrev p16_18_22 := refine p16_18 (4,false) (some ⟨true,true,4⟩)
def t16_18_22 : PartialAudit := .closed (.cycle 11 7 false (1))
theorem c16_18_22 : canonicalCheck 89 p16_18_22 5 t16_18_22 = true := by decide +kernel
theorem nr16_18_22 : canonicalResiduals p16_18_22 5 t16_18_22 = [] := by decide +kernel
abbrev p16_18_23 := refine p16_18 (4,false) (some ⟨true,true,5⟩)
def t16_18_23 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 11 20 false (1),
.cycle 11 13 false (1),
.cycle 15 3 false (-1),
.cycle 11 18 false (1),
.cycle 11 13 false (1),
.last 19 (5,false),
.cycle 11 15 false (1),
.cycle 14 26 true (-2),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 5, 32, 64, 64],[5, 1, 5, 5, 1, 4, 64],112⟩,
.cycle 11 13 false (1),
.cycle 14 26 true (-2),
.last 22 (5,false),
.cycle 6 12 false (1),
.cycle 14 5 false (0),
.cycle 15 3 false (-1),
.cycle 8 10 false (1),
.cycle 13 5 false (0),
.last 19 (5,false),
.cycle 11 7 false (1),
.cycle 11 11 false (1),
.cycle 11 9 false (1),
.cycle 14 5 false (0),
.cycle 11 11 false (1),
.last 22 (5,false)]))
theorem c16_18_23 : canonicalCheck 89 p16_18_23 6 t16_18_23 = true := by decide +kernel
theorem nr16_18_23 : canonicalResiduals p16_18_23 6 t16_18_23 = [] := by decide +kernel
def k16_18 : Move → PartialAudit := byPartialMove [t16_18_00,t16_18_01,t16_18_02,t16_18_03,t16_18_04,t16_18_05,t16_18_06,t16_18_07,t16_18_08,t16_18_09,t16_18_10,t16_18_11,t16_18_12,t16_18_13,t16_18_14,t16_18_15,t16_18_16,t16_18_17,t16_18_18,t16_18_19,t16_18_20,t16_18_21,t16_18_22,t16_18_23]
def t16_18 : PartialAudit := .split 16 (4,false) k16_18
theorem q16_18 : zipQueryOK 89 p16_18 16 (4,false) = true := by decide
theorem ck16_18 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_18 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_18 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_18_00
  · exact c16_18_06
  · exact c16_18_12
  · exact c16_18_18
  · exact c16_18_01
  · exact c16_18_07
  · exact c16_18_13
  · exact c16_18_19
  · exact c16_18_02
  · exact c16_18_08
  · exact c16_18_14
  · exact c16_18_20
  · exact c16_18_03
  · exact c16_18_09
  · exact c16_18_15
  · exact c16_18_21
  · exact c16_18_04
  · exact c16_18_10
  · exact c16_18_16
  · exact c16_18_22
  · exact c16_18_05
  · exact c16_18_11
  · exact c16_18_17
  · exact c16_18_23
theorem c16_18 : canonicalCheck 89 p16_18 5 t16_18 = true := by
  simp only [t16_18,canonicalCheck,q16_18,Bool.true_and]
  exact allMoves_of _ ck16_18
theorem nr16_18 : canonicalResiduals p16_18 5 t16_18 = [] := by
  unfold t16_18
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_18_00
  · exact nr16_18_06
  · exact nr16_18_12
  · exact nr16_18_18
  · exact nr16_18_01
  · exact nr16_18_07
  · exact nr16_18_13
  · exact nr16_18_19
  · exact nr16_18_02
  · exact nr16_18_08
  · exact nr16_18_14
  · exact nr16_18_20
  · exact nr16_18_03
  · exact nr16_18_09
  · exact nr16_18_15
  · exact nr16_18_21
  · exact nr16_18_04
  · exact nr16_18_10
  · exact nr16_18_16
  · exact nr16_18_22
  · exact nr16_18_05
  · exact nr16_18_11
  · exact nr16_18_17
  · exact nr16_18_23
abbrev p16_19 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,true,1⟩)
def t16_19 : PartialAudit := .closed (.cycle 10 4 true (-1))
theorem c16_19 : canonicalCheck 89 p16_19 5 t16_19 = true := by decide +kernel
theorem nr16_19 : canonicalResiduals p16_19 5 t16_19 = [] := by decide +kernel
abbrev p16_20 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,true,2⟩)
def t16_20 : PartialAudit := .closed (.cycle 12 2 true (-1))
theorem c16_20 : canonicalCheck 89 p16_20 5 t16_20 = true := by decide +kernel
theorem nr16_20 : canonicalResiduals p16_20 5 t16_20 = [] := by decide +kernel
abbrev p16_21 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,true,3⟩)
def t16_21 : PartialAudit := .closed (.cycle 5 9 false (1))
theorem c16_21 : canonicalCheck 89 p16_21 5 t16_21 = true := by decide +kernel
theorem nr16_21 : canonicalResiduals p16_21 5 t16_21 = [] := by decide +kernel
abbrev p16_22 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨true,true,4⟩)
abbrev p16_22_00 := refine p16_22 (4,false) (some ⟨false,false,0⟩)
def t16_22_00 : PartialAudit := .closed (.cycle 15 6 true (1))
theorem c16_22_00 : canonicalCheck 89 p16_22_00 5 t16_22_00 = true := by decide +kernel
theorem nr16_22_00 : canonicalResiduals p16_22_00 5 t16_22_00 = [] := by decide +kernel
abbrev p16_22_01 := refine p16_22 (4,false) (some ⟨false,false,1⟩)
def t16_22_01 : PartialAudit := .closed (.cycle 13 16 true (-1))
theorem c16_22_01 : canonicalCheck 89 p16_22_01 5 t16_22_01 = true := by decide +kernel
theorem nr16_22_01 : canonicalResiduals p16_22_01 5 t16_22_01 = [] := by decide +kernel
abbrev p16_22_02 := refine p16_22 (4,false) (some ⟨false,false,2⟩)
def t16_22_02 : PartialAudit := .closed (.cycle 16 4 true (2))
theorem c16_22_02 : canonicalCheck 89 p16_22_02 5 t16_22_02 = true := by decide +kernel
theorem nr16_22_02 : canonicalResiduals p16_22_02 5 t16_22_02 = [] := by decide +kernel
abbrev p16_22_03 := refine p16_22 (4,false) (some ⟨false,false,3⟩)
def t16_22_03 : PartialAudit := .closed (.cycle 14 8 true (0))
theorem c16_22_03 : canonicalCheck 89 p16_22_03 5 t16_22_03 = true := by decide +kernel
theorem nr16_22_03 : canonicalResiduals p16_22_03 5 t16_22_03 = [] := by decide +kernel
abbrev p16_22_04 := refine p16_22 (4,false) (some ⟨false,false,4⟩)
def t16_22_04 : PartialAudit := .closed (.cycle 17 2 true (3))
theorem c16_22_04 : canonicalCheck 89 p16_22_04 5 t16_22_04 = true := by decide +kernel
theorem nr16_22_04 : canonicalResiduals p16_22_04 5 t16_22_04 = [] := by decide +kernel
abbrev p16_22_05 := refine p16_22 (4,false) (some ⟨false,false,5⟩)
def t16_22_05 : PartialAudit := .closed (.split 19 (5,true) (byMove [
.last 37 (5,false),
.cycle 13 17 true (-1),
.last 37 (5,false),
.last 33 (5,false),
.last 33 (5,false),
.last 24 (5,false),
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 13 16 true (-1),
.cycle 13 13 true (-1),
.last 21 (5,false),
.last 20 (5,false),
.cycle 14 8 true (0),
.cycle 15 8 true (1),
.cycle 15 6 true (1),
.cycle 11 10 true (-1),
.cycle 16 4 true (2),
.last 24 (5,false),
.cycle 13 16 true (-1),
.cycle 13 15 true (-1),
.cycle 13 14 true (-1),
.cycle 11 11 true (-1),
.cycle 18 2 true (3),
.last 20 (5,false)]))
theorem c16_22_05 : canonicalCheck 89 p16_22_05 6 t16_22_05 = true := by decide +kernel
theorem nr16_22_05 : canonicalResiduals p16_22_05 6 t16_22_05 = [] := by decide +kernel
abbrev p16_22_06 := refine p16_22 (4,false) (some ⟨false,true,0⟩)
def t16_22_06 : PartialAudit := .closed (.cycle 0 19 true (-1))
theorem c16_22_06 : canonicalCheck 89 p16_22_06 5 t16_22_06 = true := by decide +kernel
theorem nr16_22_06 : canonicalResiduals p16_22_06 5 t16_22_06 = [] := by decide +kernel
abbrev p16_22_07 := refine p16_22 (4,false) (some ⟨false,true,1⟩)
def t16_22_07 : PartialAudit := .closed (.cycle 14 14 true (0))
theorem c16_22_07 : canonicalCheck 89 p16_22_07 5 t16_22_07 = true := by decide +kernel
theorem nr16_22_07 : canonicalResiduals p16_22_07 5 t16_22_07 = [] := by decide +kernel
abbrev p16_22_08 := refine p16_22 (4,false) (some ⟨false,true,2⟩)
def t16_22_08 : PartialAudit := .closed (.cycle 13 15 true (-1))
theorem c16_22_08 : canonicalCheck 89 p16_22_08 5 t16_22_08 = true := by decide +kernel
theorem nr16_22_08 : canonicalResiduals p16_22_08 5 t16_22_08 = [] := by decide +kernel
abbrev p16_22_09 := refine p16_22 (4,false) (some ⟨false,true,3⟩)
def t16_22_09 : PartialAudit := .closed (.cycle 13 12 true (-1))
theorem c16_22_09 : canonicalCheck 89 p16_22_09 5 t16_22_09 = true := by decide +kernel
theorem nr16_22_09 : canonicalResiduals p16_22_09 5 t16_22_09 = [] := by decide +kernel
abbrev p16_22_10 := refine p16_22 (4,false) (some ⟨false,true,4⟩)
def t16_22_10 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c16_22_10 : canonicalCheck 89 p16_22_10 5 t16_22_10 = true := by decide +kernel
theorem nr16_22_10 : canonicalResiduals p16_22_10 5 t16_22_10 = [] := by decide +kernel
abbrev p16_22_11 := refine p16_22 (4,false) (some ⟨false,true,5⟩)
def t16_22_11 : PartialAudit := .closed (.split 19 (5,false) (byMove [
.cycle 13 16 true (-1),
.cycle 13 15 true (-1),
.cycle 13 14 true (-1),
.cycle 11 11 true (-1),
.cycle 18 2 true (4),
.last 21 (5,true),
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 13 18 true (-1),
.cycle 13 15 true (-1),
.cycle 18 2 true (4),
.cycle 19 1 true (5),
.cycle 13 18 true (-1),
.cycle 16 6 true (2),
.cycle 13 20 true (-1),
.cycle 13 12 true (-1),
.last 21 (5,true),
.last 21 (5,true),
.last 29 (5,true),
.cycle 1 19 true (-1),
.cycle 14 14 true (0),
.cycle 15 11 true (1),
.cycle 18 2 true (4),
.cycle 19 1 true (5)]))
theorem c16_22_11 : canonicalCheck 89 p16_22_11 6 t16_22_11 = true := by decide +kernel
theorem nr16_22_11 : canonicalResiduals p16_22_11 6 t16_22_11 = [] := by decide +kernel
abbrev p16_22_12 := refine p16_22 (4,false) (some ⟨true,false,0⟩)
def t16_22_12 : PartialAudit := .closed (.cycle 14 7 true (0))
theorem c16_22_12 : canonicalCheck 89 p16_22_12 5 t16_22_12 = true := by decide +kernel
theorem nr16_22_12 : canonicalResiduals p16_22_12 5 t16_22_12 = [] := by decide +kernel
abbrev p16_22_13 := refine p16_22 (4,false) (some ⟨true,false,1⟩)
def t16_22_13 : PartialAudit := .closed (.cycle 15 7 true (1))
theorem c16_22_13 : canonicalCheck 89 p16_22_13 5 t16_22_13 = true := by decide +kernel
theorem nr16_22_13 : canonicalResiduals p16_22_13 5 t16_22_13 = [] := by decide +kernel
abbrev p16_22_14 := refine p16_22 (4,false) (some ⟨true,false,2⟩)
def t16_22_14 : PartialAudit := .closed (.cycle 15 5 true (1))
theorem c16_22_14 : canonicalCheck 89 p16_22_14 5 t16_22_14 = true := by decide +kernel
theorem nr16_22_14 : canonicalResiduals p16_22_14 5 t16_22_14 = [] := by decide +kernel
abbrev p16_22_15 := refine p16_22 (4,false) (some ⟨true,false,3⟩)
def t16_22_15 : PartialAudit := .closed (.cycle 11 9 true (-1))
theorem c16_22_15 : canonicalCheck 89 p16_22_15 5 t16_22_15 = true := by decide +kernel
theorem nr16_22_15 : canonicalResiduals p16_22_15 5 t16_22_15 = [] := by decide +kernel
abbrev p16_22_16 := refine p16_22 (4,false) (some ⟨true,false,4⟩)
def t16_22_16 : PartialAudit := .closed (.cycle 16 3 true (2))
theorem c16_22_16 : canonicalCheck 89 p16_22_16 5 t16_22_16 = true := by decide +kernel
theorem nr16_22_16 : canonicalResiduals p16_22_16 5 t16_22_16 = [] := by decide +kernel
abbrev p16_22_17 := refine p16_22 (4,false) (some ⟨true,false,5⟩)
def t16_22_17 : PartialAudit := .closed (.split 19 (5,true) (byMove [
.last 37 (5,false),
.cycle 13 19 true (-1),
.last 37 (5,false),
.last 33 (5,false),
.last 33 (5,false),
.last 24 (5,false),
.cycle 13 21 true (-1),
.last 50 (5,false),
.last 34 (5,false),
.cycle 13 19 true (-1),
.cycle 17 3 true (3),
.last 21 (5,false),
.cycle 11 9 true (-1),
.cycle 14 9 true (0),
.cycle 14 7 true (0),
.cycle 13 11 true (-1),
.cycle 15 5 true (1),
.last 24 (5,false),
.cycle 15 7 true (1),
.cycle 13 17 true (-1),
.cycle 16 5 true (2),
.cycle 14 9 true (0),
.cycle 17 3 true (3),
.last 21 (5,false)]))
theorem c16_22_17 : canonicalCheck 89 p16_22_17 6 t16_22_17 = true := by decide +kernel
theorem nr16_22_17 : canonicalResiduals p16_22_17 6 t16_22_17 = [] := by decide +kernel
abbrev p16_22_18 := refine p16_22 (4,false) (some ⟨true,true,0⟩)
def t16_22_18 : PartialAudit := .closed (.cycle 13 15 true (-1))
theorem c16_22_18 : canonicalCheck 89 p16_22_18 5 t16_22_18 = true := by decide +kernel
theorem nr16_22_18 : canonicalResiduals p16_22_18 5 t16_22_18 = [] := by decide +kernel
abbrev p16_22_19 := refine p16_22 (4,false) (some ⟨true,true,1⟩)
def t16_22_19 : PartialAudit := .closed (.cycle 13 14 true (-1))
theorem c16_22_19 : canonicalCheck 89 p16_22_19 5 t16_22_19 = true := by decide +kernel
theorem nr16_22_19 : canonicalResiduals p16_22_19 5 t16_22_19 = [] := by decide +kernel
abbrev p16_22_20 := refine p16_22 (4,false) (some ⟨true,true,2⟩)
def t16_22_20 : PartialAudit := .closed (.cycle 13 13 true (-1))
theorem c16_22_20 : canonicalCheck 89 p16_22_20 5 t16_22_20 = true := by decide +kernel
theorem nr16_22_20 : canonicalResiduals p16_22_20 5 t16_22_20 = [] := by decide +kernel
abbrev p16_22_21 := refine p16_22 (4,false) (some ⟨true,true,3⟩)
def t16_22_21 : PartialAudit := .closed (.cycle 11 10 true (-1))
theorem c16_22_21 : canonicalCheck 89 p16_22_21 5 t16_22_21 = true := by decide +kernel
theorem nr16_22_21 : canonicalResiduals p16_22_21 5 t16_22_21 = [] := by decide +kernel
abbrev p16_22_22 := refine p16_22 (4,false) (some ⟨true,true,4⟩)
def t16_22_22 : PartialAudit := .closed (.cycle 18 1 true (4))
theorem c16_22_22 : canonicalCheck 89 p16_22_22 5 t16_22_22 = true := by decide +kernel
theorem nr16_22_22 : canonicalResiduals p16_22_22 5 t16_22_22 = [] := by decide +kernel
abbrev p16_22_23 := refine p16_22 (4,false) (some ⟨true,true,5⟩)
def t16_22_23 : PartialAudit := .closed (.split 19 (5,false) (byMove [
.cycle 15 7 true (1),
.cycle 13 17 true (-1),
.cycle 16 5 true (2),
.cycle 14 9 true (0),
.cycle 17 3 true (3),
.last 20 (5,true),
.cycle 0 20 true (-1),
.cycle 14 15 true (0),
.cycle 13 16 true (-1),
.cycle 13 13 true (-1),
.cycle 18 2 true (4),
.cycle 19 1 true (5),
.cycle 14 8 true (0),
.cycle 15 8 true (1),
.cycle 15 6 true (1),
.cycle 11 10 true (-1),
.cycle 16 4 true (2),
.last 20 (5,true),
.cycle 13 16 true (-1),
.cycle 13 15 true (-1),
.cycle 13 14 true (-1),
.cycle 11 11 true (-1),
.cycle 18 2 true (4),
.cycle 19 1 true (5)]))
theorem c16_22_23 : canonicalCheck 89 p16_22_23 6 t16_22_23 = true := by decide +kernel
theorem nr16_22_23 : canonicalResiduals p16_22_23 6 t16_22_23 = [] := by decide +kernel
def k16_22 : Move → PartialAudit := byPartialMove [t16_22_00,t16_22_01,t16_22_02,t16_22_03,t16_22_04,t16_22_05,t16_22_06,t16_22_07,t16_22_08,t16_22_09,t16_22_10,t16_22_11,t16_22_12,t16_22_13,t16_22_14,t16_22_15,t16_22_16,t16_22_17,t16_22_18,t16_22_19,t16_22_20,t16_22_21,t16_22_22,t16_22_23]
def t16_22 : PartialAudit := .split 18 (4,false) k16_22
theorem q16_22 : zipQueryOK 89 p16_22 18 (4,false) = true := by decide
theorem ck16_22 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_22 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_22 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_22_00
  · exact c16_22_06
  · exact c16_22_12
  · exact c16_22_18
  · exact c16_22_01
  · exact c16_22_07
  · exact c16_22_13
  · exact c16_22_19
  · exact c16_22_02
  · exact c16_22_08
  · exact c16_22_14
  · exact c16_22_20
  · exact c16_22_03
  · exact c16_22_09
  · exact c16_22_15
  · exact c16_22_21
  · exact c16_22_04
  · exact c16_22_10
  · exact c16_22_16
  · exact c16_22_22
  · exact c16_22_05
  · exact c16_22_11
  · exact c16_22_17
  · exact c16_22_23
theorem c16_22 : canonicalCheck 89 p16_22 5 t16_22 = true := by
  simp only [t16_22,canonicalCheck,q16_22,Bool.true_and]
  exact allMoves_of _ ck16_22
theorem nr16_22 : canonicalResiduals p16_22 5 t16_22 = [] := by
  unfold t16_22
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_22_00
  · exact nr16_22_06
  · exact nr16_22_12
  · exact nr16_22_18
  · exact nr16_22_01
  · exact nr16_22_07
  · exact nr16_22_13
  · exact nr16_22_19
  · exact nr16_22_02
  · exact nr16_22_08
  · exact nr16_22_14
  · exact nr16_22_20
  · exact nr16_22_03
  · exact nr16_22_09
  · exact nr16_22_15
  · exact nr16_22_21
  · exact nr16_22_04
  · exact nr16_22_10
  · exact nr16_22_16
  · exact nr16_22_22
  · exact nr16_22_05
  · exact nr16_22_11
  · exact nr16_22_17
  · exact nr16_22_23
end BB6.Agent19Raw40.Raw40C1LC1RA
