import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p11 := refine p (2,true) (some ⟨false,true,5⟩)
def t11 : PartialAudit := .unresolved
theorem c11 : canonicalCheck 89 p11 6 t11 = true := by decide +kernel
abbrev p12 := refine p (2,true) (some ⟨true,false,0⟩)
def t12 : PartialAudit := .closed (.cycle 6 7 false (1))
theorem c12 : canonicalCheck 89 p12 4 t12 = true := by decide +kernel
theorem nr12 : canonicalResiduals p12 4 t12 = [] := by decide +kernel
abbrev p13 := refine p (2,true) (some ⟨true,false,1⟩)
def t13 : PartialAudit := .closed (.cycle 12 5 false (0))
theorem c13 : canonicalCheck 89 p13 4 t13 = true := by decide +kernel
theorem nr13 : canonicalResiduals p13 4 t13 = [] := by decide +kernel
abbrev p14 := refine p (2,true) (some ⟨true,false,2⟩)
def t14 : PartialAudit := .closed (.cycle 7 7 false (1))
theorem c14 : canonicalCheck 89 p14 4 t14 = true := by decide +kernel
theorem nr14 : canonicalResiduals p14 4 t14 = [] := by decide +kernel
abbrev p15 := refine p (2,true) (some ⟨true,false,3⟩)
def t15 : PartialAudit := .closed (.cycle 8 5 false (1))
theorem c15 : canonicalCheck 89 p15 4 t15 = true := by decide +kernel
theorem nr15 : canonicalResiduals p15 4 t15 = [] := by decide +kernel
abbrev p16_00 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,false,0⟩)
abbrev p16_00_00 := refine p16_00 (4,false) (some ⟨false,false,0⟩)
def t16_00_00 : PartialAudit := .closed (.cycle 14 17 false (1))
theorem c16_00_00 : canonicalCheck 89 p16_00_00 5 t16_00_00 = true := by decide +kernel
theorem nr16_00_00 : canonicalResiduals p16_00_00 5 t16_00_00 = [] := by decide +kernel
abbrev p16_00_01 := refine p16_00 (4,false) (some ⟨false,false,1⟩)
def t16_00_01 : PartialAudit := .closed (.cycle 16 21 false (1))
theorem c16_00_01 : canonicalCheck 89 p16_00_01 5 t16_00_01 = true := by decide +kernel
theorem nr16_00_01 : canonicalResiduals p16_00_01 5 t16_00_01 = [] := by decide +kernel
abbrev p16_00_02 := refine p16_00 (4,false) (some ⟨false,false,2⟩)
def t16_00_02 : PartialAudit := .closed (.cycle 32 1 false (-4))
theorem c16_00_02 : canonicalCheck 89 p16_00_02 5 t16_00_02 = true := by decide +kernel
theorem nr16_00_02 : canonicalResiduals p16_00_02 5 t16_00_02 = [] := by decide +kernel
abbrev p16_00_03 := refine p16_00 (4,false) (some ⟨false,false,3⟩)
def t16_00_03 : PartialAudit := .closed (.cycle 31 1 false (-5))
theorem c16_00_03 : canonicalCheck 89 p16_00_03 5 t16_00_03 = true := by decide +kernel
theorem nr16_00_03 : canonicalResiduals p16_00_03 5 t16_00_03 = [] := by decide +kernel
abbrev p16_00_04 := refine p16_00 (4,false) (some ⟨false,false,4⟩)
def t16_00_04 : PartialAudit := .closed (.cycle 30 1 false (-4))
theorem c16_00_04 : canonicalCheck 89 p16_00_04 5 t16_00_04 = true := by decide +kernel
theorem nr16_00_04 : canonicalResiduals p16_00_04 5 t16_00_04 = [] := by decide +kernel
abbrev p16_00_05 := refine p16_00 (4,false) (some ⟨false,false,5⟩)
def t16_00_05 : PartialAudit := .closed (.split 31 (5,false) (byMove [
.cycle 23 13 false (1),
.cycle 8 28 false (1),
.cycle 33 1 false (-5),
.cycle 32 1 false (-6),
.cycle 30 2 false (-4),
.cycle 31 1 false (-5),
.cycle 9 23 false (1),
.cycle 12 21 false (1),
.cycle 7 25 false (1),
.cycle 32 1 false (-4),
.cycle 30 2 true (-5),
.last 33 (5,true),
.cycle 21 11 false (1),
.cycle 16 36 false (1),
.cycle 19 13 false (1),
.cycle 32 1 false (-6),
.cycle 30 2 false (-4),
.cycle 31 1 false (-5),
.cycle 16 19 false (1),
.cycle 15 17 false (1),
.cycle 16 21 false (1),
.cycle 8 25 false (1),
.last 33 (5,true),
.last 33 (5,true)]))
theorem c16_00_05 : canonicalCheck 89 p16_00_05 6 t16_00_05 = true := by decide +kernel
theorem nr16_00_05 : canonicalResiduals p16_00_05 6 t16_00_05 = [] := by decide +kernel
abbrev p16_00_06 := refine p16_00 (4,false) (some ⟨false,true,0⟩)
def t16_00_06 : PartialAudit := .closed (.cycle 6 25 false (1))
theorem c16_00_06 : canonicalCheck 89 p16_00_06 5 t16_00_06 = true := by decide +kernel
theorem nr16_00_06 : canonicalResiduals p16_00_06 5 t16_00_06 = [] := by decide +kernel
abbrev p16_00_07 := refine p16_00 (4,false) (some ⟨false,true,1⟩)
def t16_00_07 : PartialAudit := .closed (.cycle 28 4 true (-4))
theorem c16_00_07 : canonicalCheck 89 p16_00_07 5 t16_00_07 = true := by decide +kernel
theorem nr16_00_07 : canonicalResiduals p16_00_07 5 t16_00_07 = [] := by decide +kernel
abbrev p16_00_08 := refine p16_00 (4,false) (some ⟨false,true,2⟩)
def t16_00_08 : PartialAudit := .closed (.cycle 29 2 true (-4))
theorem c16_00_08 : canonicalCheck 89 p16_00_08 5 t16_00_08 = true := by decide +kernel
theorem nr16_00_08 : canonicalResiduals p16_00_08 5 t16_00_08 = [] := by decide +kernel
abbrev p16_00_09 := refine p16_00 (4,false) (some ⟨false,true,3⟩)
def t16_00_09 : PartialAudit := .closed (.cycle 8 23 false (1))
theorem c16_00_09 : canonicalCheck 89 p16_00_09 5 t16_00_09 = true := by decide +kernel
theorem nr16_00_09 : canonicalResiduals p16_00_09 5 t16_00_09 = [] := by decide +kernel
abbrev p16_00_10 := refine p16_00 (4,false) (some ⟨false,true,4⟩)
def t16_00_10 : PartialAudit := .closed (.cycle 16 33 false (1))
theorem c16_00_10 : canonicalCheck 89 p16_00_10 5 t16_00_10 = true := by decide +kernel
theorem nr16_00_10 : canonicalResiduals p16_00_10 5 t16_00_10 = [] := by decide +kernel
abbrev p16_00_11 := refine p16_00 (4,false) (some ⟨false,true,5⟩)
def t16_00_11 : PartialAudit := .closed (.split 31 (5,true) (byMove [
.cycle 16 33 false (1),
.cycle 11 31 false (1),
.cycle 33 1 false (-3),
.cycle 32 1 false (-4),
.last 33 (5,false),
.last 32 (5,false),
.cycle 18 14 true (-4),
.cycle 16 20 true (-4),
.cycle 7 28 true (-4),
.cycle 20 12 true (-4),
.cycle 23 14 true (-4),
.last 33 (5,false),
.cycle 9 23 false (1),
.cycle 12 21 false (1),
.cycle 7 25 false (1),
.cycle 32 1 false (-4),
.cycle 30 2 true (-4),
.last 32 (5,false),
.cycle 28 4 true (-4),
.cycle 22 10 true (-4),
.cycle 16 35 false (1),
.cycle 5 27 false (1),
.cycle 11 31 false (1),
.last 33 (5,false)]))
theorem c16_00_11 : canonicalCheck 89 p16_00_11 6 t16_00_11 = true := by decide +kernel
theorem nr16_00_11 : canonicalResiduals p16_00_11 6 t16_00_11 = [] := by decide +kernel
abbrev p16_00_12 := refine p16_00 (4,false) (some ⟨true,false,0⟩)
def t16_00_12 : PartialAudit := .closed (.cycle 9 22 false (1))
theorem c16_00_12 : canonicalCheck 89 p16_00_12 5 t16_00_12 = true := by decide +kernel
theorem nr16_00_12 : canonicalResiduals p16_00_12 5 t16_00_12 = [] := by decide +kernel
abbrev p16_00_13 := refine p16_00 (4,false) (some ⟨true,false,1⟩)
def t16_00_13 : PartialAudit := .closed (.cycle 12 20 false (1))
theorem c16_00_13 : canonicalCheck 89 p16_00_13 5 t16_00_13 = true := by decide +kernel
theorem nr16_00_13 : canonicalResiduals p16_00_13 5 t16_00_13 = [] := by decide +kernel
abbrev p16_00_14 := refine p16_00 (4,false) (some ⟨true,false,2⟩)
def t16_00_14 : PartialAudit := .closed (.cycle 7 24 false (1))
theorem c16_00_14 : canonicalCheck 89 p16_00_14 5 t16_00_14 = true := by decide +kernel
theorem nr16_00_14 : canonicalResiduals p16_00_14 5 t16_00_14 = [] := by decide +kernel
abbrev p16_00_15 := refine p16_00 (4,false) (some ⟨true,false,3⟩)
def t16_00_15 : PartialAudit := .closed (.cycle 31 1 false (-5))
theorem c16_00_15 : canonicalCheck 89 p16_00_15 5 t16_00_15 = true := by decide +kernel
theorem nr16_00_15 : canonicalResiduals p16_00_15 5 t16_00_15 = [] := by decide +kernel
abbrev p16_00_16 := refine p16_00 (4,false) (some ⟨true,false,4⟩)
def t16_00_16 : PartialAudit := .closed (.cycle 30 1 false (-4))
theorem c16_00_16 : canonicalCheck 89 p16_00_16 5 t16_00_16 = true := by decide +kernel
theorem nr16_00_16 : canonicalResiduals p16_00_16 5 t16_00_16 = [] := by decide +kernel
abbrev p16_00_17 := refine p16_00 (4,false) (some ⟨true,false,5⟩)
def t16_00_17 : PartialAudit := .closed (.split 31 (5,false) (byMove [
.cycle 14 18 false (1),
.cycle 16 22 false (1),
.cycle 33 1 false (-5),
.cycle 32 1 false (-6),
.cycle 30 2 false (-4),
.cycle 31 1 false (-5),
.cycle 6 26 false (1),
.cycle 28 5 false (-2),
.cycle 29 3 false (-3),
.cycle 8 24 false (1),
.cycle 13 19 false (1),
.last 32 (5,true),
.cycle 9 23 false (1),
.cycle 12 21 false (1),
.cycle 7 25 false (1),
.cycle 32 1 false (-6),
.cycle 30 2 false (-4),
.cycle 31 1 false (-5),
.cycle 28 4 false (-2),
.cycle 10 22 false (1),
.cycle 12 20 false (1),
.cycle 5 27 false (1),
.cycle 17 15 false (1),
.last 32 (5,true)]))
theorem c16_00_17 : canonicalCheck 89 p16_00_17 6 t16_00_17 = true := by decide +kernel
theorem nr16_00_17 : canonicalResiduals p16_00_17 6 t16_00_17 = [] := by decide +kernel
abbrev p16_00_18 := refine p16_00 (4,false) (some ⟨true,true,0⟩)
def t16_00_18 : PartialAudit := .closed (.cycle 28 3 false (-2))
theorem c16_00_18 : canonicalCheck 89 p16_00_18 5 t16_00_18 = true := by decide +kernel
theorem nr16_00_18 : canonicalResiduals p16_00_18 5 t16_00_18 = [] := by decide +kernel
abbrev p16_00_19 := refine p16_00 (4,false) (some ⟨true,true,1⟩)
def t16_00_19 : PartialAudit := .closed (.cycle 10 21 false (1))
theorem c16_00_19 : canonicalCheck 89 p16_00_19 5 t16_00_19 = true := by decide +kernel
theorem nr16_00_19 : canonicalResiduals p16_00_19 5 t16_00_19 = [] := by decide +kernel
abbrev p16_00_20 := refine p16_00 (4,false) (some ⟨true,true,2⟩)
def t16_00_20 : PartialAudit := .closed (.cycle 12 19 false (1))
theorem c16_00_20 : canonicalCheck 89 p16_00_20 5 t16_00_20 = true := by decide +kernel
theorem nr16_00_20 : canonicalResiduals p16_00_20 5 t16_00_20 = [] := by decide +kernel
abbrev p16_00_21 := refine p16_00 (4,false) (some ⟨true,true,3⟩)
def t16_00_21 : PartialAudit := .closed (.cycle 5 26 false (1))
theorem c16_00_21 : canonicalCheck 89 p16_00_21 5 t16_00_21 = true := by decide +kernel
theorem nr16_00_21 : canonicalResiduals p16_00_21 5 t16_00_21 = [] := by decide +kernel
abbrev p16_00_22 := refine p16_00 (4,false) (some ⟨true,true,4⟩)
def t16_00_22 : PartialAudit := .closed (.cycle 16 29 false (1))
theorem c16_00_22 : canonicalCheck 89 p16_00_22 5 t16_00_22 = true := by decide +kernel
theorem nr16_00_22 : canonicalResiduals p16_00_22 5 t16_00_22 = [] := by decide +kernel
abbrev p16_00_23 := refine p16_00 (4,false) (some ⟨true,true,5⟩)
def t16_00_23 : PartialAudit := .closed (.split 31 (5,true) (byMove [
.cycle 16 29 false (1),
.cycle 11 29 false (1),
.cycle 29 3 false (-3),
.cycle 16 27 false (1),
.cycle 16 29 false (1),
.last 33 (5,false),
.cycle 11 31 false (1),
.cycle 11 37 false (1),
.cycle 11 35 false (1),
.cycle 11 29 false (1),
.cycle 11 31 false (1),
.last 33 (5,false),
.cycle 6 26 false (1),
.cycle 28 5 false (-2),
.cycle 29 3 false (-3),
.cycle 8 24 false (1),
.cycle 13 19 false (1),
.last 33 (5,false),
.cycle 11 21 false (1),
.cycle 11 27 false (1),
.cycle 16 31 false (1),
.cycle 28 5 false (-2),
.cycle 27 5 false (-1),
.last 33 (5,false)]))
theorem c16_00_23 : canonicalCheck 89 p16_00_23 6 t16_00_23 = true := by decide +kernel
theorem nr16_00_23 : canonicalResiduals p16_00_23 6 t16_00_23 = [] := by decide +kernel
def k16_00 : Move → PartialAudit := byPartialMove [t16_00_00,t16_00_01,t16_00_02,t16_00_03,t16_00_04,t16_00_05,t16_00_06,t16_00_07,t16_00_08,t16_00_09,t16_00_10,t16_00_11,t16_00_12,t16_00_13,t16_00_14,t16_00_15,t16_00_16,t16_00_17,t16_00_18,t16_00_19,t16_00_20,t16_00_21,t16_00_22,t16_00_23]
def t16_00 : PartialAudit := .split 30 (4,false) k16_00
theorem q16_00 : zipQueryOK 89 p16_00 30 (4,false) = true := by decide
theorem ck16_00 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_00 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_00 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_00_00
  · exact c16_00_06
  · exact c16_00_12
  · exact c16_00_18
  · exact c16_00_01
  · exact c16_00_07
  · exact c16_00_13
  · exact c16_00_19
  · exact c16_00_02
  · exact c16_00_08
  · exact c16_00_14
  · exact c16_00_20
  · exact c16_00_03
  · exact c16_00_09
  · exact c16_00_15
  · exact c16_00_21
  · exact c16_00_04
  · exact c16_00_10
  · exact c16_00_16
  · exact c16_00_22
  · exact c16_00_05
  · exact c16_00_11
  · exact c16_00_17
  · exact c16_00_23
theorem c16_00 : canonicalCheck 89 p16_00 5 t16_00 = true := by
  simp only [t16_00,canonicalCheck,q16_00,Bool.true_and]
  exact allMoves_of _ ck16_00
theorem nr16_00 : canonicalResiduals p16_00 5 t16_00 = [] := by
  unfold t16_00
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_00_00
  · exact nr16_00_06
  · exact nr16_00_12
  · exact nr16_00_18
  · exact nr16_00_01
  · exact nr16_00_07
  · exact nr16_00_13
  · exact nr16_00_19
  · exact nr16_00_02
  · exact nr16_00_08
  · exact nr16_00_14
  · exact nr16_00_20
  · exact nr16_00_03
  · exact nr16_00_09
  · exact nr16_00_15
  · exact nr16_00_21
  · exact nr16_00_04
  · exact nr16_00_10
  · exact nr16_00_16
  · exact nr16_00_22
  · exact nr16_00_05
  · exact nr16_00_11
  · exact nr16_00_17
  · exact nr16_00_23
abbrev p16_01 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,false,1⟩)
def t16_01 : PartialAudit := .closed (.cycle 17 6 true (-2))
theorem c16_01 : canonicalCheck 89 p16_01 5 t16_01 = true := by decide +kernel
theorem nr16_01 : canonicalResiduals p16_01 5 t16_01 = [] := by decide +kernel
abbrev p16_02 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,false,2⟩)
def t16_02 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c16_02 : canonicalCheck 89 p16_02 5 t16_02 = true := by decide +kernel
theorem nr16_02 : canonicalResiduals p16_02 5 t16_02 = [] := by decide +kernel
abbrev p16_03 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,false,3⟩)
def t16_03 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_03 : canonicalCheck 89 p16_03 5 t16_03 = true := by decide +kernel
theorem nr16_03 : canonicalResiduals p16_03 5 t16_03 = [] := by decide +kernel
abbrev p16_04 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,false,4⟩)
abbrev p16_04_00 := refine p16_04 (4,false) (some ⟨false,false,0⟩)
def t16_04_00 : PartialAudit := .closed (.cycle 0 27 false (3))
theorem c16_04_00 : canonicalCheck 89 p16_04_00 5 t16_04_00 = true := by decide +kernel
theorem nr16_04_00 : canonicalResiduals p16_04_00 5 t16_04_00 = [] := by decide +kernel
abbrev p16_04_01 := refine p16_04 (4,false) (some ⟨false,false,1⟩)
def t16_04_01 : PartialAudit := .closed (.cycle 8 11 false (1))
theorem c16_04_01 : canonicalCheck 89 p16_04_01 5 t16_04_01 = true := by decide +kernel
theorem nr16_04_01 : canonicalResiduals p16_04_01 5 t16_04_01 = [] := by decide +kernel
abbrev p16_04_02 := refine p16_04 (4,false) (some ⟨false,false,2⟩)
def t16_04_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_04_02 : canonicalCheck 89 p16_04_02 5 t16_04_02 = true := by decide +kernel
theorem nr16_04_02 : canonicalResiduals p16_04_02 5 t16_04_02 = [] := by decide +kernel
abbrev p16_04_03 := refine p16_04 (4,false) (some ⟨false,false,3⟩)
def t16_04_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_04_03 : canonicalCheck 89 p16_04_03 5 t16_04_03 = true := by decide +kernel
theorem nr16_04_03 : canonicalResiduals p16_04_03 5 t16_04_03 = [] := by decide +kernel
abbrev p16_04_04 := refine p16_04 (4,false) (some ⟨false,false,4⟩)
def t16_04_04 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_04_04 : canonicalCheck 89 p16_04_04 5 t16_04_04 = true := by decide +kernel
theorem nr16_04_04 : canonicalResiduals p16_04_04 5 t16_04_04 = [] := by decide +kernel
abbrev p16_04_05 := refine p16_04 (4,false) (some ⟨false,false,5⟩)
def t16_04_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 16 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 0 36 false (3),
.cycle 8 23 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 14 2 true (-3),
.last 18 (5,true),
.cycle 11 24 false (1),
.cycle 12 5 false (0),
.cycle 11 28 false (1),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 19 32 false (-1),
.cycle 1 27 false (3),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 17 (5,true),
.last 18 (5,true)]))
theorem c16_04_05 : canonicalCheck 89 p16_04_05 6 t16_04_05 = true := by decide +kernel
theorem nr16_04_05 : canonicalResiduals p16_04_05 6 t16_04_05 = [] := by decide +kernel
abbrev p16_04_06 := refine p16_04 (4,false) (some ⟨false,true,0⟩)
def t16_04_06 : PartialAudit := .closed (.cycle 9 6 true (-2))
theorem c16_04_06 : canonicalCheck 89 p16_04_06 5 t16_04_06 = true := by decide +kernel
theorem nr16_04_06 : canonicalResiduals p16_04_06 5 t16_04_06 = [] := by decide +kernel
abbrev p16_04_07 := refine p16_04 (4,false) (some ⟨false,true,1⟩)
def t16_04_07 : PartialAudit := .closed (.cycle 12 4 true (-2))
theorem c16_04_07 : canonicalCheck 89 p16_04_07 5 t16_04_07 = true := by decide +kernel
theorem nr16_04_07 : canonicalResiduals p16_04_07 5 t16_04_07 = [] := by decide +kernel
abbrev p16_04_08 := refine p16_04 (4,false) (some ⟨false,true,2⟩)
def t16_04_08 : PartialAudit := .closed (.cycle 7 8 true (-2))
theorem c16_04_08 : canonicalCheck 89 p16_04_08 5 t16_04_08 = true := by decide +kernel
theorem nr16_04_08 : canonicalResiduals p16_04_08 5 t16_04_08 = [] := by decide +kernel
abbrev p16_04_09 := refine p16_04 (4,false) (some ⟨false,true,3⟩)
def t16_04_09 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c16_04_09 : canonicalCheck 89 p16_04_09 5 t16_04_09 = true := by decide +kernel
theorem nr16_04_09 : canonicalResiduals p16_04_09 5 t16_04_09 = [] := by decide +kernel
abbrev p16_04_10 := refine p16_04 (4,false) (some ⟨false,true,4⟩)
def t16_04_10 : PartialAudit := .closed (.cycle 26 1 true (2))
theorem c16_04_10 : canonicalCheck 89 p16_04_10 5 t16_04_10 = true := by decide +kernel
theorem nr16_04_10 : canonicalResiduals p16_04_10 5 t16_04_10 = [] := by decide +kernel
abbrev p16_04_11 := refine p16_04 (4,false) (some ⟨false,true,5⟩)
def t16_04_11 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 36 false (3),
.cycle 8 23 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 14 2 true (-2),
.cycle 15 1 false (-1),
.cycle 6 10 true (-2),
.last 20 (5,true),
.last 18 (5,true),
.cycle 8 8 true (-2),
.cycle 26 2 true (2),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 17 (5,true),
.cycle 15 1 false (-1),
.last 19 (5,true),
.cycle 10 6 true (-2),
.cycle 12 4 true (-2),
.cycle 5 11 false (1),
.last 21 (5,true),
.last 16 (5,true)]))
theorem c16_04_11 : canonicalCheck 89 p16_04_11 6 t16_04_11 = true := by decide +kernel
theorem nr16_04_11 : canonicalResiduals p16_04_11 6 t16_04_11 = [] := by decide +kernel
abbrev p16_04_12 := refine p16_04 (4,false) (some ⟨true,false,0⟩)
def t16_04_12 : PartialAudit := .closed (.cycle 11 38 false (1))
theorem c16_04_12 : canonicalCheck 89 p16_04_12 5 t16_04_12 = true := by decide +kernel
theorem nr16_04_12 : canonicalResiduals p16_04_12 5 t16_04_12 = [] := by decide +kernel
abbrev p16_04_13 := refine p16_04 (4,false) (some ⟨true,false,1⟩)
def t16_04_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c16_04_13 : canonicalCheck 89 p16_04_13 5 t16_04_13 = true := by decide +kernel
theorem nr16_04_13 : canonicalResiduals p16_04_13 5 t16_04_13 = [] := by decide +kernel
abbrev p16_04_14 := refine p16_04 (4,false) (some ⟨true,false,2⟩)
def t16_04_14 : PartialAudit := .closed (.cycle 11 44 false (1))
theorem c16_04_14 : canonicalCheck 89 p16_04_14 5 t16_04_14 = true := by decide +kernel
theorem nr16_04_14 : canonicalResiduals p16_04_14 5 t16_04_14 = [] := by decide +kernel
abbrev p16_04_15 := refine p16_04 (4,false) (some ⟨true,false,3⟩)
def t16_04_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_04_15 : canonicalCheck 89 p16_04_15 5 t16_04_15 = true := by decide +kernel
theorem nr16_04_15 : canonicalResiduals p16_04_15 5 t16_04_15 = [] := by decide +kernel
abbrev p16_04_16 := refine p16_04 (4,false) (some ⟨true,false,4⟩)
def t16_04_16 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_04_16 : canonicalCheck 89 p16_04_16 5 t16_04_16 = true := by decide +kernel
theorem nr16_04_16 : canonicalResiduals p16_04_16 5 t16_04_16 = [] := by decide +kernel
abbrev p16_04_17 := refine p16_04 (4,false) (some ⟨true,false,5⟩)
def t16_04_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 13 7 false (-1),
.cycle 25 32 false (-1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 11 50 false (1),
.cycle 56 5 false (-4),
.cycle 14 3 false (-2),
.cycle 11 44 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 14 4 false (-2),
.cycle 11 38 false (1),
.cycle 12 4 false (0),
.cycle 5 11 false (1),
.cycle 13 4 false (-1),
.last 16 (5,true)]))
theorem c16_04_17 : canonicalCheck 89 p16_04_17 6 t16_04_17 = true := by decide +kernel
theorem nr16_04_17 : canonicalResiduals p16_04_17 6 t16_04_17 = [] := by decide +kernel
abbrev p16_04_18 := refine p16_04 (4,false) (some ⟨true,true,0⟩)
def t16_04_18 : PartialAudit := .closed (.cycle 48 3 false (-4))
theorem c16_04_18 : canonicalCheck 89 p16_04_18 5 t16_04_18 = true := by decide +kernel
theorem nr16_04_18 : canonicalResiduals p16_04_18 5 t16_04_18 = [] := by decide +kernel
abbrev p16_04_19 := refine p16_04 (4,false) (some ⟨true,true,1⟩)
def t16_04_19 : PartialAudit := .closed (.cycle 1 30 false (3))
theorem c16_04_19 : canonicalCheck 89 p16_04_19 5 t16_04_19 = true := by decide +kernel
theorem nr16_04_19 : canonicalResiduals p16_04_19 5 t16_04_19 = [] := by decide +kernel
abbrev p16_04_20 := refine p16_04 (4,false) (some ⟨true,true,2⟩)
def t16_04_20 : PartialAudit := .closed (.cycle 8 19 false (1))
theorem c16_04_20 : canonicalCheck 89 p16_04_20 5 t16_04_20 = true := by decide +kernel
theorem nr16_04_20 : canonicalResiduals p16_04_20 5 t16_04_20 = [] := by decide +kernel
abbrev p16_04_21 := refine p16_04 (4,false) (some ⟨true,true,3⟩)
def t16_04_21 : PartialAudit := .closed (.cycle 8 8 false (1))
theorem c16_04_21 : canonicalCheck 89 p16_04_21 5 t16_04_21 = true := by decide +kernel
theorem nr16_04_21 : canonicalResiduals p16_04_21 5 t16_04_21 = [] := by decide +kernel
abbrev p16_04_22 := refine p16_04 (4,false) (some ⟨true,true,4⟩)
def t16_04_22 : PartialAudit := .closed (.cycle 58 1 true (-6))
theorem c16_04_22 : canonicalCheck 89 p16_04_22 5 t16_04_22 = true := by decide +kernel
theorem nr16_04_22 : canonicalResiduals p16_04_22 5 t16_04_22 = [] := by decide +kernel
abbrev p16_04_23 := refine p16_04 (4,false) (some ⟨true,true,5⟩)
def t16_04_23 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 11 50 false (1),
.last 59 (5,true),
.last 18 (5,true),
.cycle 11 44 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 16 104 false (1),
.last 20 (5,true),
.last 18 (5,true),
.cycle 8 19 false (1),
.cycle 26 2 true (2),
.last 16 (5,true),
.cycle 6 10 false (1),
.last 20 (5,true),
.last 18 (5,true),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 11 5 false (1),
.last 51 (5,true),
.cycle 2 30 false (3),
.last 20 (5,true),
.cycle 58 2 true (-6),
.last 16 (5,true)]))
theorem c16_04_23 : canonicalCheck 89 p16_04_23 6 t16_04_23 = true := by decide +kernel
theorem nr16_04_23 : canonicalResiduals p16_04_23 6 t16_04_23 = [] := by decide +kernel
def k16_04 : Move → PartialAudit := byPartialMove [t16_04_00,t16_04_01,t16_04_02,t16_04_03,t16_04_04,t16_04_05,t16_04_06,t16_04_07,t16_04_08,t16_04_09,t16_04_10,t16_04_11,t16_04_12,t16_04_13,t16_04_14,t16_04_15,t16_04_16,t16_04_17,t16_04_18,t16_04_19,t16_04_20,t16_04_21,t16_04_22,t16_04_23]
def t16_04 : PartialAudit := .split 14 (4,false) k16_04
theorem q16_04 : zipQueryOK 89 p16_04 14 (4,false) = true := by decide
theorem ck16_04 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16_04 (4,false) (some m)) (max 5 (m.next.val+1)) (k16_04 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_04_00
  · exact c16_04_06
  · exact c16_04_12
  · exact c16_04_18
  · exact c16_04_01
  · exact c16_04_07
  · exact c16_04_13
  · exact c16_04_19
  · exact c16_04_02
  · exact c16_04_08
  · exact c16_04_14
  · exact c16_04_20
  · exact c16_04_03
  · exact c16_04_09
  · exact c16_04_15
  · exact c16_04_21
  · exact c16_04_04
  · exact c16_04_10
  · exact c16_04_16
  · exact c16_04_22
  · exact c16_04_05
  · exact c16_04_11
  · exact c16_04_17
  · exact c16_04_23
theorem c16_04 : canonicalCheck 89 p16_04 5 t16_04 = true := by
  simp only [t16_04,canonicalCheck,q16_04,Bool.true_and]
  exact allMoves_of _ ck16_04
theorem nr16_04 : canonicalResiduals p16_04 5 t16_04 = [] := by
  unfold t16_04
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_04_00
  · exact nr16_04_06
  · exact nr16_04_12
  · exact nr16_04_18
  · exact nr16_04_01
  · exact nr16_04_07
  · exact nr16_04_13
  · exact nr16_04_19
  · exact nr16_04_02
  · exact nr16_04_08
  · exact nr16_04_14
  · exact nr16_04_20
  · exact nr16_04_03
  · exact nr16_04_09
  · exact nr16_04_15
  · exact nr16_04_21
  · exact nr16_04_04
  · exact nr16_04_10
  · exact nr16_04_16
  · exact nr16_04_22
  · exact nr16_04_05
  · exact nr16_04_11
  · exact nr16_04_17
  · exact nr16_04_23
abbrev p16_05 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,false,5⟩)
abbrev p16_05_00 := refine p16_05 (5,false) (some ⟨false,false,0⟩)
def t16_05_00 : PartialAudit := .closed (.split 24 (5,true) (byMove [
.last 37 (4,false),
.cycle 22 6 true (-3),
.last 26 (4,false),
.cycle 5 28 false (1),
.cycle 0 27 false (3),
.cycle 0 27 false (3),
.last 49 (4,false),
.last 45 (4,false),
.last 53 (4,false),
.cycle 8 19 false (1),
.last 25 (4,false),
.cycle 22 6 true (-2),
.cycle 6 19 false (1),
.last 28 (4,false),
.last 26 (4,false),
.cycle 8 17 false (1),
.far false 5 ⟨0,[0, 1, 2, 3, 2, 2, 4, 1, 2, 2],[128, 256, 8, 0, 1073741824, 1048576, 524288, 1048576, 32768, 1073741824, 1073741824, 128, 8192, 16384, 32768, 1073745984, 1073741824, 1074291072, 128, 256, 134217728, 0, 1073741824, 1073741824, 8192, 16384, 32768, 0, 1073741824, 1048576, 1073741824],[262144, 64, 1073741824, 262144, 134217728, 1073741824, 1073741824, 262144, 262144, 0, 1073741824, 262144, 1073745984, 4096, 1074008128, 1073745984, 1209590144, 1074008128, 0, 64, 1073741824, 1073741824, 128, 1073741824, 262144, 4096, 1073741824, 262144, 1073741824, 1073741824, 1073741824],1472984914⟩,
.cycle 25 6 false (-3),
.cycle 19 6 true (-2),
.cycle 22 4 true (-2),
.cycle 17 8 true (-2),
.cycle 4 21 false (2),
.last 25 (4,false),
.last 28 (4,false)]))
theorem c16_05_00 : canonicalCheck 89 p16_05_00 6 t16_05_00 = true := by decide +kernel
theorem nr16_05_00 : canonicalResiduals p16_05_00 6 t16_05_00 = [] := by decide +kernel
abbrev p16_05_01 := refine p16_05 (5,false) (some ⟨false,false,1⟩)
def t16_05_01 : PartialAudit := .closed (.cycle 8 11 false (1))
theorem c16_05_01 : canonicalCheck 89 p16_05_01 6 t16_05_01 = true := by decide +kernel
theorem nr16_05_01 : canonicalResiduals p16_05_01 6 t16_05_01 = [] := by decide +kernel
abbrev p16_05_02 := refine p16_05 (5,false) (some ⟨false,false,2⟩)
def t16_05_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c16_05_02 : canonicalCheck 89 p16_05_02 6 t16_05_02 = true := by decide +kernel
theorem nr16_05_02 : canonicalResiduals p16_05_02 6 t16_05_02 = [] := by decide +kernel
abbrev p16_05_03 := refine p16_05 (5,false) (some ⟨false,false,3⟩)
def t16_05_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_05_03 : canonicalCheck 89 p16_05_03 6 t16_05_03 = true := by decide +kernel
theorem nr16_05_03 : canonicalResiduals p16_05_03 6 t16_05_03 = [] := by decide +kernel
abbrev p16_05_04 := refine p16_05 (5,false) (some ⟨false,false,4⟩)
def t16_05_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 0 16 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 20 (5,true),
.last 24 (5,true),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 35 1 true (1),
.cycle 14 2 true (-3),
.last 22 (5,true),
.cycle 12 5 false (0),
.last 24 (5,true),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 20 (5,true),
.last 24 (5,true),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 19 (5,true),
.cycle 13 4 false (-1)]))
theorem c16_05_04 : canonicalCheck 89 p16_05_04 6 t16_05_04 = true := by decide +kernel
theorem nr16_05_04 : canonicalResiduals p16_05_04 6 t16_05_04 = [] := by decide +kernel
abbrev p16_05_05 := refine p16_05 (5,false) (some ⟨false,false,5⟩)
def t16_05_05 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_05_05 : canonicalCheck 89 p16_05_05 6 t16_05_05 = true := by decide +kernel
theorem nr16_05_05 : canonicalResiduals p16_05_05 6 t16_05_05 = [] := by decide +kernel
abbrev p16_05_06 := refine p16_05 (5,false) (some ⟨false,true,0⟩)
def t16_05_06 : PartialAudit := .closed (.cycle 9 6 true (-2))
theorem c16_05_06 : canonicalCheck 89 p16_05_06 6 t16_05_06 = true := by decide +kernel
theorem nr16_05_06 : canonicalResiduals p16_05_06 6 t16_05_06 = [] := by decide +kernel
abbrev p16_05_07 := refine p16_05 (5,false) (some ⟨false,true,1⟩)
def t16_05_07 : PartialAudit := .closed (.cycle 12 4 true (-2))
theorem c16_05_07 : canonicalCheck 89 p16_05_07 6 t16_05_07 = true := by decide +kernel
theorem nr16_05_07 : canonicalResiduals p16_05_07 6 t16_05_07 = [] := by decide +kernel
abbrev p16_05_08 := refine p16_05 (5,false) (some ⟨false,true,2⟩)
def t16_05_08 : PartialAudit := .closed (.cycle 7 8 true (-2))
theorem c16_05_08 : canonicalCheck 89 p16_05_08 6 t16_05_08 = true := by decide +kernel
theorem nr16_05_08 : canonicalResiduals p16_05_08 6 t16_05_08 = [] := by decide +kernel
abbrev p16_05_09 := refine p16_05 (5,false) (some ⟨false,true,3⟩)
def t16_05_09 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c16_05_09 : canonicalCheck 89 p16_05_09 6 t16_05_09 = true := by decide +kernel
theorem nr16_05_09 : canonicalResiduals p16_05_09 6 t16_05_09 = [] := by decide +kernel
abbrev p16_05_10 := refine p16_05 (5,false) (some ⟨false,true,4⟩)
def t16_05_10 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 20 (5,true),
.last 24 (5,true),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 14 2 true (-2),
.cycle 6 10 true (-2),
.cycle 15 4 true (-1),
.cycle 15 2 true (-1),
.cycle 8 8 true (-2),
.cycle 27 1 true (3),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 13 4 true (-2),
.cycle 15 3 false (0),
.cycle 10 6 true (-2),
.cycle 12 4 true (-2),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c16_05_10 : canonicalCheck 89 p16_05_10 6 t16_05_10 = true := by decide +kernel
theorem nr16_05_10 : canonicalResiduals p16_05_10 6 t16_05_10 = [] := by decide +kernel
abbrev p16_05_11 := refine p16_05 (5,false) (some ⟨false,true,5⟩)
def t16_05_11 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 44 (4,false),
.cycle 8 22 false (2),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.last 17 (4,false),
.cycle 26 1 true (2),
.cycle 6 50 true (-2),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 42 true (-2),
.cycle 22 1 true (2),
.cycle 20 1 true (4),
.cycle 9 8 true (-2),
.cycle 12 6 true (-2),
.cycle 7 10 true (-2),
.cycle 17 1 false (-1),
.last 17 (4,false),
.cycle 15 2 true (-1),
.last 19 (4,false),
.cycle 10 34 true (-2),
.cycle 17 22 true (-1),
.cycle 5 12 true (-2),
.last 19 (4,false),
.cycle 20 1 true (4)]))
theorem c16_05_11 : canonicalCheck 89 p16_05_11 6 t16_05_11 = true := by decide +kernel
theorem nr16_05_11 : canonicalResiduals p16_05_11 6 t16_05_11 = [] := by decide +kernel
abbrev p16_05_12 := refine p16_05 (5,false) (some ⟨true,false,0⟩)
def t16_05_12 : PartialAudit := .closed (.split 22 (5,true) (byMove [
.last 35 (4,false),
.cycle 20 6 true (-3),
.last 24 (4,false),
.cycle 5 26 false (1),
.cycle 11 38 false (1),
.cycle 11 38 false (1),
.cycle 6 23 false (1),
.cycle 6 21 false (1),
.cycle 6 25 false (1),
.cycle 8 17 false (1),
.last 23 (4,false),
.cycle 9 22 false (1),
.cycle 6 17 false (1),
.last 26 (4,false),
.last 24 (4,false),
.cycle 8 15 false (1),
.far false 5 ⟨0,[0, 1, 2, 3, 2, 2, 4, 1, 2, 2],[128, 256, 8, 0, 1073741824, 262144, 524288, 1048576, 32768, 1073741824, 1073741824, 0, 8192, 16384, 32768, 1073745984, 1073741824, 1073745984, 128, 256, 134217728, 0, 1073741824, 1073741824, 8192, 16384, 32768, 0, 1073741824, 262144, 1073741824],[262144, 64, 1073741824, 262144, 128, 1073741824, 1073741824, 262144, 262144, 0, 1073741824, 262144, 1073745984, 4096, 1074008128, 1073745984, 1074274432, 1074008128, 0, 64, 1073741824, 1073741824, 128, 1073741824, 262144, 4096, 1073741824, 262144, 1073741824, 1073741824, 1073741824],1472984914⟩,
.cycle 9 16 false (1),
.cycle 17 6 true (-2),
.cycle 20 4 true (-2),
.cycle 17 8 true (-2),
.cycle 4 19 false (2),
.last 23 (4,false),
.last 26 (4,false)]))
theorem c16_05_12 : canonicalCheck 89 p16_05_12 6 t16_05_12 = true := by decide +kernel
theorem nr16_05_12 : canonicalResiduals p16_05_12 6 t16_05_12 = [] := by decide +kernel
abbrev p16_05_13 := refine p16_05 (5,false) (some ⟨true,false,1⟩)
def t16_05_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c16_05_13 : canonicalCheck 89 p16_05_13 6 t16_05_13 = true := by decide +kernel
theorem nr16_05_13 : canonicalResiduals p16_05_13 6 t16_05_13 = [] := by decide +kernel
abbrev p16_05_14 := refine p16_05 (5,false) (some ⟨true,false,2⟩)
def t16_05_14 : PartialAudit := .closed (.split 24 (5,true) (byMove [
.last 37 (4,false),
.cycle 22 6 true (-3),
.last 26 (4,false),
.cycle 5 28 false (1),
.cycle 11 44 false (1),
.cycle 11 44 false (1),
.last 32 (4,false),
.last 30 (4,false),
.last 34 (4,false),
.cycle 8 19 false (1),
.last 25 (4,false),
.cycle 7 28 false (1),
.cycle 6 19 false (1),
.last 28 (4,false),
.last 26 (4,false),
.cycle 8 17 false (1),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 0, 16777216, 262144, 524288, 1048576, 32768, 16777216, 16777216, 16777216, 8192, 16384, 32768, 16781376, 16777216, 16781376, 128, 256, 8, 0, 16777216, 0, 16777216],[262144, 64, 16777216, 262144, 128, 16777216, 16777216, 262144, 262144, 0, 16777216, 262144, 16781376, 4096, 16781376, 16781376, 17309696, 16781376, 0, 64, 16777216, 16777216, 128, 16777216, 16777216],21757778⟩,
.cycle 7 20 false (1),
.cycle 19 6 true (-2),
.cycle 22 4 true (-2),
.cycle 19 8 true (-2),
.cycle 4 21 false (2),
.last 25 (4,false),
.cycle 12 14 false (1)]))
theorem c16_05_14 : canonicalCheck 89 p16_05_14 6 t16_05_14 = true := by decide +kernel
theorem nr16_05_14 : canonicalResiduals p16_05_14 6 t16_05_14 = [] := by decide +kernel
abbrev p16_05_15 := refine p16_05 (5,false) (some ⟨true,false,3⟩)
def t16_05_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c16_05_15 : canonicalCheck 89 p16_05_15 6 t16_05_15 = true := by decide +kernel
theorem nr16_05_15 : canonicalResiduals p16_05_15 6 t16_05_15 = [] := by decide +kernel
abbrev p16_05_16 := refine p16_05 (5,false) (some ⟨true,false,4⟩)
def t16_05_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 20 (5,true),
.last 26 (5,true),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 26 (5,true),
.last 22 (5,true),
.cycle 15 2 true (-3),
.last 24 (5,true),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.cycle 15 3 false (-2),
.last 22 (5,true),
.cycle 12 4 false (0),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c16_05_16 : canonicalCheck 89 p16_05_16 6 t16_05_16 = true := by decide +kernel
theorem nr16_05_16 : canonicalResiduals p16_05_16 6 t16_05_16 = [] := by decide +kernel
abbrev p16_05_17 := refine p16_05 (5,false) (some ⟨true,false,5⟩)
def t16_05_17 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c16_05_17 : canonicalCheck 89 p16_05_17 6 t16_05_17 = true := by decide +kernel
theorem nr16_05_17 : canonicalResiduals p16_05_17 6 t16_05_17 = [] := by decide +kernel
abbrev p16_05_18 := refine p16_05 (5,false) (some ⟨true,true,0⟩)
def t16_05_18 : PartialAudit := .closed (.split 20 (5,true) (byMove [
.last 43 (4,false),
.cycle 8 17 false (1),
.cycle 22 1 false (-2),
.cycle 21 1 false (-3),
.last 21 (4,false),
.last 50 (4,false),
.cycle 9 12 true (-2),
.cycle 12 10 true (-2),
.cycle 7 14 true (-2),
.cycle 21 1 false (-1),
.last 21 (4,false),
.last 24 (4,false),
.cycle 6 23 false (1),
.cycle 10 23 false (1),
.last 32 (4,false),
.cycle 21 1 false (-3),
.last 21 (4,false),
.last 24 (4,false),
.cycle 15 6 true (-2),
.cycle 18 4 true (-2),
.cycle 15 8 true (-2),
.cycle 8 14 false (1),
.last 21 (4,false),
.cycle 11 11 false (1)]))
theorem c16_05_18 : canonicalCheck 89 p16_05_18 6 t16_05_18 = true := by decide +kernel
theorem nr16_05_18 : canonicalResiduals p16_05_18 6 t16_05_18 = [] := by decide +kernel
abbrev p16_05_19 := refine p16_05 (5,false) (some ⟨true,true,1⟩)
def t16_05_19 : PartialAudit := .closed (.split 18 (5,true) (byMove [
.last 41 (4,false),
.cycle 8 15 false (1),
.cycle 20 1 false (-2),
.cycle 19 1 false (-3),
.last 19 (4,false),
.cycle 1 30 false (3),
.cycle 9 10 true (-2),
.cycle 12 8 true (-2),
.cycle 7 12 true (-2),
.cycle 19 1 false (-1),
.last 19 (4,false),
.cycle 10 10 true (-2),
.cycle 6 21 false (1),
.cycle 12 8 false (0),
.last 30 (4,false),
.cycle 19 1 false (-3),
.last 19 (4,false),
.cycle 10 19 false (1),
.cycle 16 6 true (-2),
.cycle 15 4 true (-2),
.cycle 16 8 true (-2),
.cycle 8 12 false (1),
.last 19 (4,false),
.cycle 16 6 true (-2)]))
theorem c16_05_19 : canonicalCheck 89 p16_05_19 6 t16_05_19 = true := by decide +kernel
theorem nr16_05_19 : canonicalResiduals p16_05_19 6 t16_05_19 = [] := by decide +kernel
abbrev p16_05_20 := refine p16_05 (5,false) (some ⟨true,true,2⟩)
def t16_05_20 : PartialAudit := .closed (.split 22 (5,true) (byMove [
.last 45 (4,false),
.cycle 8 19 false (1),
.cycle 24 1 false (-2),
.cycle 23 1 false (-3),
.last 23 (4,false),
.cycle 8 19 false (1),
.cycle 9 14 true (-2),
.cycle 12 12 true (-2),
.cycle 7 16 true (-2),
.cycle 23 1 false (-1),
.last 23 (4,false),
.cycle 12 12 true (-2),
.cycle 6 25 false (1),
.cycle 10 27 false (1),
.last 34 (4,false),
.cycle 23 1 false (-3),
.last 23 (4,false),
.cycle 12 28 false (1),
.cycle 17 6 true (-2),
.cycle 20 4 true (-2),
.cycle 15 8 true (-2),
.cycle 8 16 false (1),
.last 23 (4,false),
.cycle 20 4 true (-2)]))
theorem c16_05_20 : canonicalCheck 89 p16_05_20 6 t16_05_20 = true := by decide +kernel
theorem nr16_05_20 : canonicalResiduals p16_05_20 6 t16_05_20 = [] := by decide +kernel
abbrev p16_05_21 := refine p16_05 (5,false) (some ⟨true,true,3⟩)
def t16_05_21 : PartialAudit := .closed (.cycle 8 8 false (1))
theorem c16_05_21 : canonicalCheck 89 p16_05_21 6 t16_05_21 = true := by decide +kernel
theorem nr16_05_21 : canonicalResiduals p16_05_21 6 t16_05_21 = [] := by decide +kernel
abbrev p16_05_22 := refine p16_05 (5,false) (some ⟨true,true,4⟩)
def t16_05_22 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 26 (5,true),
.last 22 (5,true),
.cycle 19 1 false (-3),
.last 24 (5,true),
.cycle 13 3 false (-1),
.last 16 (5,true),
.last 24 (5,true),
.cycle 15 4 true (-1),
.cycle 15 2 true (-1),
.last 22 (5,true),
.cycle 27 1 true (3),
.last 16 (5,true),
.cycle 6 10 false (1),
.cycle 12 9 false (0),
.cycle 7 11 false (1),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 11 5 false (1),
.last 20 (5,true),
.last 18 (5,true),
.cycle 5 15 false (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c16_05_22 : canonicalCheck 89 p16_05_22 6 t16_05_22 = true := by decide +kernel
theorem nr16_05_22 : canonicalResiduals p16_05_22 6 t16_05_22 = [] := by decide +kernel
abbrev p16_05_23 := refine p16_05 (5,false) (some ⟨true,true,5⟩)
def t16_05_23 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.last 19 (4,false),
.cycle 21 6 true (-2),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.last 19 (4,false),
.cycle 58 1 true (-6),
.cycle 9 74 true (-2),
.last 20 (4,false),
.last 18 (4,false),
.cycle 8 18 false (2),
.cycle 22 1 true (2),
.cycle 20 1 true (4),
.last 19 (4,false),
.cycle 10 7 false (1),
.cycle 12 5 false (0),
.cycle 5 12 false (1),
.last 19 (4,false),
.cycle 17 3 false (-1),
.cycle 17 6 true (-2),
.cycle 19 4 true (-1),
.cycle 17 8 true (-1),
.cycle 11 7 false (1),
.last 19 (4,false),
.cycle 20 1 true (4)]))
theorem c16_05_23 : canonicalCheck 89 p16_05_23 6 t16_05_23 = true := by decide +kernel
theorem nr16_05_23 : canonicalResiduals p16_05_23 6 t16_05_23 = [] := by decide +kernel
def k16_05 : Move → PartialAudit := byPartialMove [t16_05_00,t16_05_01,t16_05_02,t16_05_03,t16_05_04,t16_05_05,t16_05_06,t16_05_07,t16_05_08,t16_05_09,t16_05_10,t16_05_11,t16_05_12,t16_05_13,t16_05_14,t16_05_15,t16_05_16,t16_05_17,t16_05_18,t16_05_19,t16_05_20,t16_05_21,t16_05_22,t16_05_23]
def t16_05 : PartialAudit := .split 14 (5,false) k16_05
theorem q16_05 : zipQueryOK 89 p16_05 14 (5,false) = true := by decide
theorem ck16_05 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p16_05 (5,false) (some m)) (max 6 (m.next.val+1)) (k16_05 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_05_00
  · exact c16_05_06
  · exact c16_05_12
  · exact c16_05_18
  · exact c16_05_01
  · exact c16_05_07
  · exact c16_05_13
  · exact c16_05_19
  · exact c16_05_02
  · exact c16_05_08
  · exact c16_05_14
  · exact c16_05_20
  · exact c16_05_03
  · exact c16_05_09
  · exact c16_05_15
  · exact c16_05_21
  · exact c16_05_04
  · exact c16_05_10
  · exact c16_05_16
  · exact c16_05_22
  · exact c16_05_05
  · exact c16_05_11
  · exact c16_05_17
  · exact c16_05_23
theorem c16_05 : canonicalCheck 89 p16_05 6 t16_05 = true := by
  simp only [t16_05,canonicalCheck,q16_05,Bool.true_and]
  exact allMoves_of _ ck16_05
theorem nr16_05 : canonicalResiduals p16_05 6 t16_05 = [] := by
  unfold t16_05
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_05_00
  · exact nr16_05_06
  · exact nr16_05_12
  · exact nr16_05_18
  · exact nr16_05_01
  · exact nr16_05_07
  · exact nr16_05_13
  · exact nr16_05_19
  · exact nr16_05_02
  · exact nr16_05_08
  · exact nr16_05_14
  · exact nr16_05_20
  · exact nr16_05_03
  · exact nr16_05_09
  · exact nr16_05_15
  · exact nr16_05_21
  · exact nr16_05_04
  · exact nr16_05_10
  · exact nr16_05_16
  · exact nr16_05_22
  · exact nr16_05_05
  · exact nr16_05_11
  · exact nr16_05_17
  · exact nr16_05_23
abbrev p16_06 := refine (refine p (2,true) (some ⟨true,false,4⟩)) (4,true) (some ⟨false,true,0⟩)
def t16_06 : PartialAudit := .closed (.cycle 6 8 true (-1))
theorem c16_06 : canonicalCheck 89 p16_06 5 t16_06 = true := by decide +kernel
theorem nr16_06 : canonicalResiduals p16_06 5 t16_06 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
