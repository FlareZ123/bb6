import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p10_20 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,true,2⟩)
abbrev p10_20_00 := refine p10_20 (4,false) (some ⟨false,false,0⟩)
def t10_20_00 : PartialAudit := .closed (.cycle 23 13 true (3))
theorem c10_20_00 : canonicalCheck 89 p10_20_00 5 t10_20_00 = true := by decide +kernel
theorem nr10_20_00 : canonicalResiduals p10_20_00 5 t10_20_00 = [] := by decide +kernel
abbrev p10_20_01 := refine p10_20 (4,false) (some ⟨false,false,1⟩)
def t10_20_01 : PartialAudit := .closed (.cycle 1 26 true (-1))
theorem c10_20_01 : canonicalCheck 89 p10_20_01 5 t10_20_01 = true := by decide +kernel
theorem nr10_20_01 : canonicalResiduals p10_20_01 5 t10_20_01 = [] := by decide +kernel
abbrev p10_20_02 := refine p10_20 (4,false) (some ⟨false,false,2⟩)
def t10_20_02 : PartialAudit := .closed (.cycle 16 11 true (2))
theorem c10_20_02 : canonicalCheck 89 p10_20_02 5 t10_20_02 = true := by decide +kernel
theorem nr10_20_02 : canonicalResiduals p10_20_02 5 t10_20_02 = [] := by decide +kernel
abbrev p10_20_03 := refine p10_20 (4,false) (some ⟨false,false,3⟩)
def t10_20_03 : PartialAudit := .closed (.cycle 14 18 true (2))
theorem c10_20_03 : canonicalCheck 89 p10_20_03 5 t10_20_03 = true := by decide +kernel
theorem nr10_20_03 : canonicalResiduals p10_20_03 5 t10_20_03 = [] := by decide +kernel
abbrev p10_20_04 := refine p10_20 (4,false) (some ⟨false,false,4⟩)
def t10_20_04 : PartialAudit := .closed (.cycle 15 13 true (2))
theorem c10_20_04 : canonicalCheck 89 p10_20_04 5 t10_20_04 = true := by decide +kernel
theorem nr10_20_04 : canonicalResiduals p10_20_04 5 t10_20_04 = [] := by decide +kernel
abbrev p10_20_05 := refine p10_20 (4,false) (some ⟨false,false,5⟩)
def t10_20_05 : PartialAudit := .closed (.split 27 (5,false) (byMove [
.cycle 23 19 true (3),
.cycle 23 15 true (3),
.cycle 2 29 true (-1),
.cycle 23 17 true (3),
.cycle 15 13 true (2),
.last 28 (5,true),
.cycle 0 28 true (-1),
.cycle 16 13 true (2),
.cycle 8 24 true (-1),
.cycle 17 11 true (2),
.cycle 26 2 true (5),
.cycle 27 1 true (5),
.cycle 14 20 true (2),
.cycle 14 16 true (2),
.cycle 14 14 true (2),
.cycle 14 18 true (2),
.cycle 24 4 true (4),
.last 28 (5,true),
.cycle 23 14 true (3),
.cycle 23 13 true (3),
.cycle 2 26 true (-1),
.cycle 19 13 true (2),
.last 29 (5,true),
.cycle 27 1 true (5)]))
theorem c10_20_05 : canonicalCheck 89 p10_20_05 6 t10_20_05 = true := by decide +kernel
theorem nr10_20_05 : canonicalResiduals p10_20_05 6 t10_20_05 = [] := by decide +kernel
abbrev p10_20_06 := refine p10_20 (4,false) (some ⟨false,true,0⟩)
def t10_20_06 : PartialAudit := .closed (.cycle 0 27 true (-1))
theorem c10_20_06 : canonicalCheck 89 p10_20_06 5 t10_20_06 = true := by decide +kernel
theorem nr10_20_06 : canonicalResiduals p10_20_06 5 t10_20_06 = [] := by decide +kernel
abbrev p10_20_07 := refine p10_20 (4,false) (some ⟨false,true,1⟩)
def t10_20_07 : PartialAudit := .closed (.cycle 16 12 true (2))
theorem c10_20_07 : canonicalCheck 89 p10_20_07 5 t10_20_07 = true := by decide +kernel
theorem nr10_20_07 : canonicalResiduals p10_20_07 5 t10_20_07 = [] := by decide +kernel
abbrev p10_20_08 := refine p10_20 (4,false) (some ⟨false,true,2⟩)
def t10_20_08 : PartialAudit := .closed (.cycle 23 15 true (3))
theorem c10_20_08 : canonicalCheck 89 p10_20_08 5 t10_20_08 = true := by decide +kernel
theorem nr10_20_08 : canonicalResiduals p10_20_08 5 t10_20_08 = [] := by decide +kernel
abbrev p10_20_09 := refine p10_20 (4,false) (some ⟨false,true,3⟩)
def t10_20_09 : PartialAudit := .closed (.cycle 8 22 true (-1))
theorem c10_20_09 : canonicalCheck 89 p10_20_09 5 t10_20_09 = true := by decide +kernel
theorem nr10_20_09 : canonicalResiduals p10_20_09 5 t10_20_09 = [] := by decide +kernel
abbrev p10_20_10 := refine p10_20 (4,false) (some ⟨false,true,4⟩)
def t10_20_10 : PartialAudit := .closed (.cycle 26 1 true (6))
theorem c10_20_10 : canonicalCheck 89 p10_20_10 5 t10_20_10 = true := by decide +kernel
theorem nr10_20_10 : canonicalResiduals p10_20_10 5 t10_20_10 = [] := by decide +kernel
abbrev p10_20_11 := refine p10_20 (4,false) (some ⟨false,true,5⟩)
def t10_20_11 : PartialAudit := .closed (.split 27 (5,false) (byMove [
.cycle 0 28 true (-1),
.cycle 16 13 true (2),
.cycle 8 24 true (-1),
.cycle 17 11 true (2),
.cycle 26 2 true (6),
.last 30 (5,true),
.cycle 0 28 true (-1),
.cycle 16 13 true (2),
.cycle 12 28 true (0),
.cycle 23 15 true (3),
.cycle 26 2 true (6),
.cycle 27 1 true (7),
.cycle 23 16 true (3),
.cycle 25 4 true (5),
.cycle 23 18 true (3),
.cycle 8 22 true (-1),
.last 29 (5,true),
.last 30 (5,true),
.cycle 23 14 true (3),
.cycle 1 27 true (-1),
.cycle 16 12 true (2),
.cycle 14 19 true (2),
.cycle 26 2 true (6),
.cycle 27 1 true (7)]))
theorem c10_20_11 : canonicalCheck 89 p10_20_11 6 t10_20_11 = true := by decide +kernel
theorem nr10_20_11 : canonicalResiduals p10_20_11 6 t10_20_11 = [] := by decide +kernel
abbrev p10_20_12 := refine p10_20 (4,false) (some ⟨true,false,0⟩)
def t10_20_12 : PartialAudit := .closed (.cycle 23 15 true (3))
theorem c10_20_12 : canonicalCheck 89 p10_20_12 5 t10_20_12 = true := by decide +kernel
theorem nr10_20_12 : canonicalResiduals p10_20_12 5 t10_20_12 = [] := by decide +kernel
abbrev p10_20_13 := refine p10_20 (4,false) (some ⟨true,false,1⟩)
def t10_20_13 : PartialAudit := .closed (.cycle 25 3 true (5))
theorem c10_20_13 : canonicalCheck 89 p10_20_13 5 t10_20_13 = true := by decide +kernel
theorem nr10_20_13 : canonicalResiduals p10_20_13 5 t10_20_13 = [] := by decide +kernel
abbrev p10_20_14 := refine p10_20 (4,false) (some ⟨true,false,2⟩)
def t10_20_14 : PartialAudit := .closed (.cycle 23 17 true (3))
theorem c10_20_14 : canonicalCheck 89 p10_20_14 5 t10_20_14 = true := by decide +kernel
theorem nr10_20_14 : canonicalResiduals p10_20_14 5 t10_20_14 = [] := by decide +kernel
abbrev p10_20_15 := refine p10_20 (4,false) (some ⟨true,false,3⟩)
def t10_20_15 : PartialAudit := .closed (.cycle 18 9 true (2))
theorem c10_20_15 : canonicalCheck 89 p10_20_15 5 t10_20_15 = true := by decide +kernel
theorem nr10_20_15 : canonicalResiduals p10_20_15 5 t10_20_15 = [] := by decide +kernel
abbrev p10_20_16 := refine p10_20 (4,false) (some ⟨true,false,4⟩)
def t10_20_16 : PartialAudit := .closed (.cycle 13 15 true (1))
theorem c10_20_16 : canonicalCheck 89 p10_20_16 5 t10_20_16 = true := by decide +kernel
theorem nr10_20_16 : canonicalResiduals p10_20_16 5 t10_20_16 = [] := by decide +kernel
abbrev p10_20_17 := refine p10_20 (4,false) (some ⟨true,false,5⟩)
def t10_20_17 : PartialAudit := .closed (.split 27 (5,false) (byMove [
.cycle 23 21 true (3),
.cycle 23 17 true (3),
.cycle 12 31 true (0),
.cycle 23 19 true (3),
.cycle 23 19 true (3),
.last 28 (5,true),
.cycle 23 19 true (3),
.cycle 23 15 true (3),
.cycle 25 3 true (5),
.cycle 23 17 true (3),
.cycle 15 13 true (2),
.last 28 (5,true),
.cycle 19 11 true (2),
.cycle 21 7 true (3),
.cycle 23 5 true (3),
.cycle 19 9 true (2),
.cycle 13 15 true (1),
.last 28 (5,true),
.cycle 14 15 true (2),
.cycle 23 15 true (3),
.cycle 25 3 true (5),
.cycle 22 7 true (3),
.cycle 23 13 true (3),
.last 28 (5,true)]))
theorem c10_20_17 : canonicalCheck 89 p10_20_17 6 t10_20_17 = true := by decide +kernel
theorem nr10_20_17 : canonicalResiduals p10_20_17 6 t10_20_17 = [] := by decide +kernel
abbrev p10_20_18 := refine p10_20 (4,false) (some ⟨true,true,0⟩)
def t10_20_18 : PartialAudit := .closed (.cycle 23 13 true (3))
theorem c10_20_18 : canonicalCheck 89 p10_20_18 5 t10_20_18 = true := by decide +kernel
theorem nr10_20_18 : canonicalResiduals p10_20_18 5 t10_20_18 = [] := by decide +kernel
abbrev p10_20_19 := refine p10_20 (4,false) (some ⟨true,true,1⟩)
def t10_20_19 : PartialAudit := .closed (.cycle 1 26 true (-1))
theorem c10_20_19 : canonicalCheck 89 p10_20_19 5 t10_20_19 = true := by decide +kernel
theorem nr10_20_19 : canonicalResiduals p10_20_19 5 t10_20_19 = [] := by decide +kernel
abbrev p10_20_20 := refine p10_20 (4,false) (some ⟨true,true,2⟩)
def t10_20_20 : PartialAudit := .closed (.cycle 16 11 true (2))
theorem c10_20_20 : canonicalCheck 89 p10_20_20 5 t10_20_20 = true := by decide +kernel
theorem nr10_20_20 : canonicalResiduals p10_20_20 5 t10_20_20 = [] := by decide +kernel
abbrev p10_20_21 := refine p10_20 (4,false) (some ⟨true,true,3⟩)
def t10_20_21 : PartialAudit := .closed (.cycle 14 18 true (2))
theorem c10_20_21 : canonicalCheck 89 p10_20_21 5 t10_20_21 = true := by decide +kernel
theorem nr10_20_21 : canonicalResiduals p10_20_21 5 t10_20_21 = [] := by decide +kernel
abbrev p10_20_22 := refine p10_20 (4,false) (some ⟨true,true,4⟩)
def t10_20_22 : PartialAudit := .closed (.cycle 26 1 true (6))
theorem c10_20_22 : canonicalCheck 89 p10_20_22 5 t10_20_22 = true := by decide +kernel
theorem nr10_20_22 : canonicalResiduals p10_20_22 5 t10_20_22 = [] := by decide +kernel
abbrev p10_20_23 := refine p10_20 (4,false) (some ⟨true,true,5⟩)
def t10_20_23 : PartialAudit := .closed (.split 27 (5,false) (byMove [
.cycle 23 19 true (3),
.cycle 23 15 true (3),
.cycle 25 3 true (5),
.cycle 23 17 true (3),
.cycle 15 13 true (2),
.last 28 (5,true),
.cycle 0 28 true (-1),
.cycle 16 13 true (2),
.cycle 8 24 true (-1),
.cycle 17 11 true (2),
.cycle 26 2 true (6),
.cycle 27 1 true (7),
.cycle 14 20 true (2),
.cycle 14 16 true (2),
.cycle 14 14 true (2),
.cycle 14 18 true (2),
.cycle 24 4 true (4),
.last 28 (5,true),
.cycle 23 14 true (3),
.cycle 23 13 true (3),
.cycle 2 26 true (-1),
.cycle 19 13 true (2),
.cycle 26 2 true (6),
.cycle 27 1 true (7)]))
theorem c10_20_23 : canonicalCheck 89 p10_20_23 6 t10_20_23 = true := by decide +kernel
theorem nr10_20_23 : canonicalResiduals p10_20_23 6 t10_20_23 = [] := by decide +kernel
def k10_20 : Move → PartialAudit := byPartialMove [t10_20_00,t10_20_01,t10_20_02,t10_20_03,t10_20_04,t10_20_05,t10_20_06,t10_20_07,t10_20_08,t10_20_09,t10_20_10,t10_20_11,t10_20_12,t10_20_13,t10_20_14,t10_20_15,t10_20_16,t10_20_17,t10_20_18,t10_20_19,t10_20_20,t10_20_21,t10_20_22,t10_20_23]
def t10_20 : PartialAudit := .split 26 (4,false) k10_20
theorem q10_20 : zipQueryOK 89 p10_20 26 (4,false) = true := by decide
theorem ck10_20 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_20 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_20 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_20_00
  · exact c10_20_06
  · exact c10_20_12
  · exact c10_20_18
  · exact c10_20_01
  · exact c10_20_07
  · exact c10_20_13
  · exact c10_20_19
  · exact c10_20_02
  · exact c10_20_08
  · exact c10_20_14
  · exact c10_20_20
  · exact c10_20_03
  · exact c10_20_09
  · exact c10_20_15
  · exact c10_20_21
  · exact c10_20_04
  · exact c10_20_10
  · exact c10_20_16
  · exact c10_20_22
  · exact c10_20_05
  · exact c10_20_11
  · exact c10_20_17
  · exact c10_20_23
theorem c10_20 : canonicalCheck 89 p10_20 5 t10_20 = true := by
  simp only [t10_20,canonicalCheck,q10_20,Bool.true_and]
  exact allMoves_of _ ck10_20
theorem nr10_20 : canonicalResiduals p10_20 5 t10_20 = [] := by
  unfold t10_20
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_20_00
  · exact nr10_20_06
  · exact nr10_20_12
  · exact nr10_20_18
  · exact nr10_20_01
  · exact nr10_20_07
  · exact nr10_20_13
  · exact nr10_20_19
  · exact nr10_20_02
  · exact nr10_20_08
  · exact nr10_20_14
  · exact nr10_20_20
  · exact nr10_20_03
  · exact nr10_20_09
  · exact nr10_20_15
  · exact nr10_20_21
  · exact nr10_20_04
  · exact nr10_20_10
  · exact nr10_20_16
  · exact nr10_20_22
  · exact nr10_20_05
  · exact nr10_20_11
  · exact nr10_20_17
  · exact nr10_20_23
abbrev p10_21 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,true,3⟩)
def t10_21 : PartialAudit := .closed (.cycle 26 7 true (1))
theorem c10_21 : canonicalCheck 89 p10_21 5 t10_21 = true := by decide +kernel
theorem nr10_21 : canonicalResiduals p10_21 5 t10_21 = [] := by decide +kernel
abbrev p10_22 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,true,4⟩)
abbrev p10_22_00 := refine p10_22 (4,false) (some ⟨false,false,0⟩)
def t10_22_00 : PartialAudit := .closed (.cycle 13 22 true (1))
theorem c10_22_00 : canonicalCheck 89 p10_22_00 5 t10_22_00 = true := by decide +kernel
theorem nr10_22_00 : canonicalResiduals p10_22_00 5 t10_22_00 = [] := by decide +kernel
abbrev p10_22_01 := refine p10_22 (4,false) (some ⟨false,false,1⟩)
def t10_22_01 : PartialAudit := .closed (.cycle 13 14 true (1))
theorem c10_22_01 : canonicalCheck 89 p10_22_01 5 t10_22_01 = true := by decide +kernel
theorem nr10_22_01 : canonicalResiduals p10_22_01 5 t10_22_01 = [] := by decide +kernel
abbrev p10_22_02 := refine p10_22 (4,false) (some ⟨false,false,2⟩)
def t10_22_02 : PartialAudit := .closed (.cycle 2 17 true (-1))
theorem c10_22_02 : canonicalCheck 89 p10_22_02 5 t10_22_02 = true := by decide +kernel
theorem nr10_22_02 : canonicalResiduals p10_22_02 5 t10_22_02 = [] := by decide +kernel
abbrev p10_22_03 := refine p10_22 (4,false) (some ⟨false,false,3⟩)
def t10_22_03 : PartialAudit := .closed (.cycle 13 32 true (1))
theorem c10_22_03 : canonicalCheck 89 p10_22_03 5 t10_22_03 = true := by decide +kernel
theorem nr10_22_03 : canonicalResiduals p10_22_03 5 t10_22_03 = [] := by decide +kernel
abbrev p10_22_04 := refine p10_22 (4,false) (some ⟨false,false,4⟩)
def t10_22_04 : PartialAudit := .closed (.cycle 15 2 true (3))
theorem c10_22_04 : canonicalCheck 89 p10_22_04 5 t10_22_04 = true := by decide +kernel
theorem nr10_22_04 : canonicalResiduals p10_22_04 5 t10_22_04 = [] := by decide +kernel
abbrev p10_22_05 := refine p10_22 (4,false) (some ⟨false,false,5⟩)
def t10_22_05 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 0 23 true (-1),
.cycle 13 15 true (1),
.last 20 (5,false),
.cycle 36 24 true (-1),
.last 27 (5,false),
.last 20 (5,false),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.cycle 30 14 true (2),
.cycle 3 15 true (-1),
.last 19 (5,false),
.last 18 (5,false),
.cycle 13 32 true (1),
.last 27 (5,false),
.cycle 13 22 true (1),
.cycle 4 72 true (-1),
.cycle 14 4 true (2),
.last 20 (5,false),
.cycle 13 14 true (1),
.cycle 13 13 true (1),
.cycle 13 12 true (1),
.cycle 11 9 true (0),
.cycle 16 2 true (3),
.last 18 (5,false)]))
theorem c10_22_05 : canonicalCheck 89 p10_22_05 6 t10_22_05 = true := by decide +kernel
theorem nr10_22_05 : canonicalResiduals p10_22_05 6 t10_22_05 = [] := by decide +kernel
abbrev p10_22_06 := refine p10_22 (4,false) (some ⟨false,true,0⟩)
def t10_22_06 : PartialAudit := .closed (.cycle 0 17 true (-1))
theorem c10_22_06 : canonicalCheck 89 p10_22_06 5 t10_22_06 = true := by decide +kernel
theorem nr10_22_06 : canonicalResiduals p10_22_06 5 t10_22_06 = [] := by decide +kernel
abbrev p10_22_07 := refine p10_22 (4,false) (some ⟨false,true,1⟩)
def t10_22_07 : PartialAudit := .closed (.cycle 14 12 true (2))
theorem c10_22_07 : canonicalCheck 89 p10_22_07 5 t10_22_07 = true := by decide +kernel
theorem nr10_22_07 : canonicalResiduals p10_22_07 5 t10_22_07 = [] := by decide +kernel
abbrev p10_22_08 := refine p10_22 (4,false) (some ⟨false,true,2⟩)
def t10_22_08 : PartialAudit := .closed (.cycle 13 13 true (1))
theorem c10_22_08 : canonicalCheck 89 p10_22_08 5 t10_22_08 = true := by decide +kernel
theorem nr10_22_08 : canonicalResiduals p10_22_08 5 t10_22_08 = [] := by decide +kernel
abbrev p10_22_09 := refine p10_22 (4,false) (some ⟨false,true,3⟩)
def t10_22_09 : PartialAudit := .closed (.cycle 13 10 true (1))
theorem c10_22_09 : canonicalCheck 89 p10_22_09 5 t10_22_09 = true := by decide +kernel
theorem nr10_22_09 : canonicalResiduals p10_22_09 5 t10_22_09 = [] := by decide +kernel
abbrev p10_22_10 := refine p10_22 (4,false) (some ⟨false,true,4⟩)
def t10_22_10 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c10_22_10 : canonicalCheck 89 p10_22_10 5 t10_22_10 = true := by decide +kernel
theorem nr10_22_10 : canonicalResiduals p10_22_10 5 t10_22_10 = [] := by decide +kernel
abbrev p10_22_11 := refine p10_22 (4,false) (some ⟨false,true,5⟩)
def t10_22_11 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 13 14 true (1),
.cycle 13 13 true (1),
.cycle 13 12 true (1),
.cycle 11 9 true (0),
.cycle 16 2 true (4),
.last 19 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.cycle 13 16 true (1),
.cycle 13 13 true (1),
.cycle 16 2 true (4),
.cycle 17 1 true (5),
.cycle 13 16 true (1),
.cycle 16 4 true (4),
.cycle 13 18 true (1),
.cycle 13 10 true (1),
.last 19 (5,true),
.last 19 (5,true),
.cycle 13 14 true (1),
.cycle 1 17 true (-1),
.cycle 14 12 true (2),
.cycle 15 9 true (3),
.cycle 16 2 true (4),
.cycle 17 1 true (5)]))
theorem c10_22_11 : canonicalCheck 89 p10_22_11 6 t10_22_11 = true := by decide +kernel
theorem nr10_22_11 : canonicalResiduals p10_22_11 6 t10_22_11 = [] := by decide +kernel
abbrev p10_22_12 := refine p10_22 (4,false) (some ⟨true,false,0⟩)
def t10_22_12 : PartialAudit := .closed (.cycle 14 5 true (2))
theorem c10_22_12 : canonicalCheck 89 p10_22_12 5 t10_22_12 = true := by decide +kernel
theorem nr10_22_12 : canonicalResiduals p10_22_12 5 t10_22_12 = [] := by decide +kernel
abbrev p10_22_13 := refine p10_22 (4,false) (some ⟨true,false,1⟩)
def t10_22_13 : PartialAudit := .closed (.cycle 15 5 true (3))
theorem c10_22_13 : canonicalCheck 89 p10_22_13 5 t10_22_13 = true := by decide +kernel
theorem nr10_22_13 : canonicalResiduals p10_22_13 5 t10_22_13 = [] := by decide +kernel
abbrev p10_22_14 := refine p10_22 (4,false) (some ⟨true,false,2⟩)
def t10_22_14 : PartialAudit := .closed (.cycle 15 3 true (3))
theorem c10_22_14 : canonicalCheck 89 p10_22_14 5 t10_22_14 = true := by decide +kernel
theorem nr10_22_14 : canonicalResiduals p10_22_14 5 t10_22_14 = [] := by decide +kernel
abbrev p10_22_15 := refine p10_22 (4,false) (some ⟨true,false,3⟩)
def t10_22_15 : PartialAudit := .closed (.cycle 11 7 true (0))
theorem c10_22_15 : canonicalCheck 89 p10_22_15 5 t10_22_15 = true := by decide +kernel
theorem nr10_22_15 : canonicalResiduals p10_22_15 5 t10_22_15 = [] := by decide +kernel
abbrev p10_22_16 := refine p10_22 (4,false) (some ⟨true,false,4⟩)
def t10_22_16 : PartialAudit := .closed (.cycle 14 3 true (2))
theorem c10_22_16 : canonicalCheck 89 p10_22_16 5 t10_22_16 = true := by decide +kernel
theorem nr10_22_16 : canonicalResiduals p10_22_16 5 t10_22_16 = [] := by decide +kernel
abbrev p10_22_17 := refine p10_22 (4,false) (some ⟨true,false,5⟩)
def t10_22_17 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.last 33 (5,false),
.cycle 13 17 true (1),
.last 20 (5,false),
.cycle 348 9 false (0),
.last 27 (5,false),
.last 20 (5,false),
.cycle 13 19 true (1),
.cycle 13 15 true (1),
.last 20 (5,false),
.cycle 13 17 true (1),
.cycle 15 3 true (3),
.last 19 (5,false),
.cycle 11 7 true (0),
.cycle 14 7 true (2),
.cycle 14 5 true (2),
.cycle 5 13 true (-1),
.cycle 13 5 true (1),
.last 20 (5,false),
.cycle 15 5 true (3),
.cycle 13 15 true (1),
.last 20 (5,false),
.cycle 14 7 true (2),
.cycle 15 3 true (3),
.last 19 (5,false)]))
theorem c10_22_17 : canonicalCheck 89 p10_22_17 6 t10_22_17 = true := by decide +kernel
theorem nr10_22_17 : canonicalResiduals p10_22_17 6 t10_22_17 = [] := by decide +kernel
abbrev p10_22_18 := refine p10_22 (4,false) (some ⟨true,true,0⟩)
def t10_22_18 : PartialAudit := .closed (.cycle 13 13 true (1))
theorem c10_22_18 : canonicalCheck 89 p10_22_18 5 t10_22_18 = true := by decide +kernel
theorem nr10_22_18 : canonicalResiduals p10_22_18 5 t10_22_18 = [] := by decide +kernel
abbrev p10_22_19 := refine p10_22 (4,false) (some ⟨true,true,1⟩)
def t10_22_19 : PartialAudit := .closed (.cycle 13 12 true (1))
theorem c10_22_19 : canonicalCheck 89 p10_22_19 5 t10_22_19 = true := by decide +kernel
theorem nr10_22_19 : canonicalResiduals p10_22_19 5 t10_22_19 = [] := by decide +kernel
abbrev p10_22_20 := refine p10_22 (4,false) (some ⟨true,true,2⟩)
def t10_22_20 : PartialAudit := .closed (.cycle 13 11 true (1))
theorem c10_22_20 : canonicalCheck 89 p10_22_20 5 t10_22_20 = true := by decide +kernel
theorem nr10_22_20 : canonicalResiduals p10_22_20 5 t10_22_20 = [] := by decide +kernel
abbrev p10_22_21 := refine p10_22 (4,false) (some ⟨true,true,3⟩)
def t10_22_21 : PartialAudit := .closed (.cycle 11 8 true (0))
theorem c10_22_21 : canonicalCheck 89 p10_22_21 5 t10_22_21 = true := by decide +kernel
theorem nr10_22_21 : canonicalResiduals p10_22_21 5 t10_22_21 = [] := by decide +kernel
abbrev p10_22_22 := refine p10_22 (4,false) (some ⟨true,true,4⟩)
def t10_22_22 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c10_22_22 : canonicalCheck 89 p10_22_22 5 t10_22_22 = true := by decide +kernel
theorem nr10_22_22 : canonicalResiduals p10_22_22 5 t10_22_22 = [] := by decide +kernel
abbrev p10_22_23 := refine p10_22 (4,false) (some ⟨true,true,5⟩)
def t10_22_23 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 15 5 true (3),
.cycle 13 15 true (1),
.cycle 16 3 true (4),
.cycle 14 7 true (2),
.cycle 15 3 true (3),
.last 18 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.cycle 13 14 true (1),
.cycle 13 11 true (1),
.cycle 16 2 true (4),
.cycle 17 1 true (5),
.cycle 14 6 true (2),
.cycle 15 6 true (3),
.cycle 15 4 true (3),
.cycle 11 8 true (0),
.cycle 14 4 true (2),
.last 18 (5,true),
.cycle 13 14 true (1),
.cycle 13 13 true (1),
.cycle 13 12 true (1),
.cycle 11 9 true (0),
.cycle 16 2 true (4),
.cycle 17 1 true (5)]))
theorem c10_22_23 : canonicalCheck 89 p10_22_23 6 t10_22_23 = true := by decide +kernel
theorem nr10_22_23 : canonicalResiduals p10_22_23 6 t10_22_23 = [] := by decide +kernel
def k10_22 : Move → PartialAudit := byPartialMove [t10_22_00,t10_22_01,t10_22_02,t10_22_03,t10_22_04,t10_22_05,t10_22_06,t10_22_07,t10_22_08,t10_22_09,t10_22_10,t10_22_11,t10_22_12,t10_22_13,t10_22_14,t10_22_15,t10_22_16,t10_22_17,t10_22_18,t10_22_19,t10_22_20,t10_22_21,t10_22_22,t10_22_23]
def t10_22 : PartialAudit := .split 16 (4,false) k10_22
theorem q10_22 : zipQueryOK 89 p10_22 16 (4,false) = true := by decide
theorem ck10_22 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_22 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_22 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_22_00
  · exact c10_22_06
  · exact c10_22_12
  · exact c10_22_18
  · exact c10_22_01
  · exact c10_22_07
  · exact c10_22_13
  · exact c10_22_19
  · exact c10_22_02
  · exact c10_22_08
  · exact c10_22_14
  · exact c10_22_20
  · exact c10_22_03
  · exact c10_22_09
  · exact c10_22_15
  · exact c10_22_21
  · exact c10_22_04
  · exact c10_22_10
  · exact c10_22_16
  · exact c10_22_22
  · exact c10_22_05
  · exact c10_22_11
  · exact c10_22_17
  · exact c10_22_23
theorem c10_22 : canonicalCheck 89 p10_22 5 t10_22 = true := by
  simp only [t10_22,canonicalCheck,q10_22,Bool.true_and]
  exact allMoves_of _ ck10_22
theorem nr10_22 : canonicalResiduals p10_22 5 t10_22 = [] := by
  unfold t10_22
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_22_00
  · exact nr10_22_06
  · exact nr10_22_12
  · exact nr10_22_18
  · exact nr10_22_01
  · exact nr10_22_07
  · exact nr10_22_13
  · exact nr10_22_19
  · exact nr10_22_02
  · exact nr10_22_08
  · exact nr10_22_14
  · exact nr10_22_20
  · exact nr10_22_03
  · exact nr10_22_09
  · exact nr10_22_15
  · exact nr10_22_21
  · exact nr10_22_04
  · exact nr10_22_10
  · exact nr10_22_16
  · exact nr10_22_22
  · exact nr10_22_05
  · exact nr10_22_11
  · exact nr10_22_17
  · exact nr10_22_23
end BB6.Agent19Raw40.Raw40C1LC1RA
