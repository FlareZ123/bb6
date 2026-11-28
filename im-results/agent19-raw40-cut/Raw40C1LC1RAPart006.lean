import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p5 := refine p (2,true) (some ⟨false,false,5⟩)
def t5 : PartialAudit := .unresolved
theorem c5 : canonicalCheck 89 p5 6 t5 = true := by decide +kernel
abbrev p6 := refine p (2,true) (some ⟨false,true,0⟩)
def t6 : PartialAudit := .closed (.cycle 6 34 true (-1))
theorem c6 : canonicalCheck 89 p6 4 t6 = true := by decide +kernel
theorem nr6 : canonicalResiduals p6 4 t6 = [] := by decide +kernel
abbrev p7 := refine p (2,true) (some ⟨false,true,1⟩)
def t7 : PartialAudit := .closed (.cycle 10 18 true (0))
theorem c7 : canonicalCheck 89 p7 4 t7 = true := by decide +kernel
theorem nr7 : canonicalResiduals p7 4 t7 = [] := by decide +kernel
abbrev p8 := refine p (2,true) (some ⟨false,true,2⟩)
def t8 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 5, 64, 64, 64],[5, 1, 4, 5, 64, 64, 64],112⟩)
theorem c8 : canonicalCheck 89 p8 4 t8 = true := by decide +kernel
theorem nr8 : canonicalResiduals p8 4 t8 = [] := by decide +kernel
abbrev p9 := refine p (2,true) (some ⟨false,true,3⟩)
def t9 : PartialAudit := .closed (.cycle 8 26 true (-1))
theorem c9 : canonicalCheck 89 p9 4 t9 = true := by decide +kernel
theorem nr9 : canonicalResiduals p9 4 t9 = [] := by decide +kernel
abbrev p10_00 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,false,0⟩)
abbrev p10_00_00 := refine p10_00 (4,false) (some ⟨false,false,0⟩)
def t10_00_00 : PartialAudit := .closed (.cycle 18 17 true (1))
theorem c10_00_00 : canonicalCheck 89 p10_00_00 5 t10_00_00 = true := by decide +kernel
theorem nr10_00_00 : canonicalResiduals p10_00_00 5 t10_00_00 = [] := by decide +kernel
abbrev p10_00_01 := refine p10_00 (4,false) (some ⟨false,false,1⟩)
def t10_00_01 : PartialAudit := .closed (.cycle 19 16 true (1))
theorem c10_00_01 : canonicalCheck 89 p10_00_01 5 t10_00_01 = true := by decide +kernel
theorem nr10_00_01 : canonicalResiduals p10_00_01 5 t10_00_01 = [] := by decide +kernel
abbrev p10_00_02 := refine p10_00 (4,false) (some ⟨false,false,2⟩)
def t10_00_02 : PartialAudit := .closed (.cycle 20 15 true (1))
theorem c10_00_02 : canonicalCheck 89 p10_00_02 5 t10_00_02 = true := by decide +kernel
theorem nr10_00_02 : canonicalResiduals p10_00_02 5 t10_00_02 = [] := by decide +kernel
abbrev p10_00_03 := refine p10_00 (4,false) (some ⟨false,false,3⟩)
def t10_00_03 : PartialAudit := .closed (.cycle 11 26 true (0))
theorem c10_00_03 : canonicalCheck 89 p10_00_03 5 t10_00_03 = true := by decide +kernel
theorem nr10_00_03 : canonicalResiduals p10_00_03 5 t10_00_03 = [] := by decide +kernel
abbrev p10_00_04 := refine p10_00 (4,false) (some ⟨false,false,4⟩)
def t10_00_04 : PartialAudit := .closed (.cycle 16 22 true (1))
theorem c10_00_04 : canonicalCheck 89 p10_00_04 5 t10_00_04 = true := by decide +kernel
theorem nr10_00_04 : canonicalResiduals p10_00_04 5 t10_00_04 = [] := by decide +kernel
abbrev p10_00_05 := refine p10_00 (4,false) (some ⟨false,false,5⟩)
def t10_00_05 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 16 21 true (1),
.cycle 18 19 true (1),
.cycle 55 1 false (-1),
.cycle 47 45 false (4),
.cycle 16 22 true (1),
.last 36 (5,true),
.cycle 0 36 true (-1),
.cycle 29 15 true (3),
.cycle 12 34 true (0),
.cycle 21 15 true (1),
.cycle 34 2 true (5),
.cycle 35 1 true (5),
.cycle 29 8 true (3),
.cycle 16 22 true (1),
.cycle 16 20 true (1),
.cycle 11 26 true (0),
.cycle 18 28 true (1),
.last 36 (5,true),
.cycle 18 18 true (1),
.cycle 19 17 true (1),
.cycle 20 16 true (1),
.cycle 11 27 true (0),
.last 37 (5,true),
.cycle 35 1 true (5)]))
theorem c10_00_05 : canonicalCheck 89 p10_00_05 6 t10_00_05 = true := by decide +kernel
theorem nr10_00_05 : canonicalResiduals p10_00_05 6 t10_00_05 = [] := by decide +kernel
abbrev p10_00_06 := refine p10_00 (4,false) (some ⟨false,true,0⟩)
def t10_00_06 : PartialAudit := .closed (.cycle 0 35 true (-1))
theorem c10_00_06 : canonicalCheck 89 p10_00_06 5 t10_00_06 = true := by decide +kernel
theorem nr10_00_06 : canonicalResiduals p10_00_06 5 t10_00_06 = [] := by decide +kernel
abbrev p10_00_07 := refine p10_00 (4,false) (some ⟨false,true,1⟩)
def t10_00_07 : PartialAudit := .closed (.cycle 29 14 true (3))
theorem c10_00_07 : canonicalCheck 89 p10_00_07 5 t10_00_07 = true := by decide +kernel
theorem nr10_00_07 : canonicalResiduals p10_00_07 5 t10_00_07 = [] := by decide +kernel
abbrev p10_00_08 := refine p10_00 (4,false) (some ⟨false,true,2⟩)
def t10_00_08 : PartialAudit := .closed (.cycle 25 21 true (1))
theorem c10_00_08 : canonicalCheck 89 p10_00_08 5 t10_00_08 = true := by decide +kernel
theorem nr10_00_08 : canonicalResiduals p10_00_08 5 t10_00_08 = [] := by decide +kernel
abbrev p10_00_09 := refine p10_00 (4,false) (some ⟨false,true,3⟩)
def t10_00_09 : PartialAudit := .closed (.cycle 12 32 true (0))
theorem c10_00_09 : canonicalCheck 89 p10_00_09 5 t10_00_09 = true := by decide +kernel
theorem nr10_00_09 : canonicalResiduals p10_00_09 5 t10_00_09 = [] := by decide +kernel
abbrev p10_00_10 := refine p10_00 (4,false) (some ⟨false,true,4⟩)
def t10_00_10 : PartialAudit := .closed (.cycle 34 1 true (6))
theorem c10_00_10 : canonicalCheck 89 p10_00_10 5 t10_00_10 = true := by decide +kernel
theorem nr10_00_10 : canonicalResiduals p10_00_10 5 t10_00_10 = [] := by decide +kernel
abbrev p10_00_11 := refine p10_00 (4,false) (some ⟨false,true,5⟩)
def t10_00_11 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 0 36 true (-1),
.cycle 29 15 true (3),
.cycle 12 34 true (0),
.cycle 21 15 true (1),
.cycle 34 2 true (6),
.last 38 (5,true),
.cycle 0 36 true (-1),
.cycle 29 15 true (3),
.cycle 12 40 true (0),
.cycle 25 21 true (1),
.cycle 34 2 true (6),
.cycle 35 1 true (7),
.cycle 18 20 true (1),
.cycle 32 4 true (4),
.cycle 18 22 true (1),
.cycle 12 32 true (0),
.last 37 (5,true),
.last 38 (5,true),
.cycle 18 18 true (1),
.cycle 1 35 true (-1),
.cycle 29 14 true (3),
.cycle 16 25 true (1),
.cycle 34 2 true (6),
.cycle 35 1 true (7)]))
theorem c10_00_11 : canonicalCheck 89 p10_00_11 6 t10_00_11 = true := by decide +kernel
theorem nr10_00_11 : canonicalResiduals p10_00_11 6 t10_00_11 = [] := by decide +kernel
abbrev p10_00_12 := refine p10_00 (4,false) (some ⟨true,false,0⟩)
def t10_00_12 : PartialAudit := .closed (.cycle 18 19 true (1))
theorem c10_00_12 : canonicalCheck 89 p10_00_12 5 t10_00_12 = true := by decide +kernel
theorem nr10_00_12 : canonicalResiduals p10_00_12 5 t10_00_12 = [] := by decide +kernel
abbrev p10_00_13 := refine p10_00 (4,false) (some ⟨true,false,1⟩)
def t10_00_13 : PartialAudit := .closed (.cycle 32 3 true (4))
theorem c10_00_13 : canonicalCheck 89 p10_00_13 5 t10_00_13 = true := by decide +kernel
theorem nr10_00_13 : canonicalResiduals p10_00_13 5 t10_00_13 = [] := by decide +kernel
abbrev p10_00_14 := refine p10_00 (4,false) (some ⟨true,false,2⟩)
def t10_00_14 : PartialAudit := .closed (.cycle 18 21 true (1))
theorem c10_00_14 : canonicalCheck 89 p10_00_14 5 t10_00_14 = true := by decide +kernel
theorem nr10_00_14 : canonicalResiduals p10_00_14 5 t10_00_14 = [] := by decide +kernel
abbrev p10_00_15 := refine p10_00 (4,false) (some ⟨true,false,3⟩)
def t10_00_15 : PartialAudit := .closed (.cycle 22 13 true (1))
theorem c10_00_15 : canonicalCheck 89 p10_00_15 5 t10_00_15 = true := by decide +kernel
theorem nr10_00_15 : canonicalResiduals p10_00_15 5 t10_00_15 = [] := by decide +kernel
abbrev p10_00_16 := refine p10_00 (4,false) (some ⟨true,false,4⟩)
def t10_00_16 : PartialAudit := .closed (.cycle 16 31 true (1))
theorem c10_00_16 : canonicalCheck 89 p10_00_16 5 t10_00_16 = true := by decide +kernel
theorem nr10_00_16 : canonicalResiduals p10_00_16 5 t10_00_16 = [] := by decide +kernel
abbrev p10_00_17 := refine p10_00 (4,false) (some ⟨true,false,5⟩)
def t10_00_17 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 18 27 true (1),
.cycle 18 21 true (1),
.cycle 55 1 false (-1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 272, 336, 344, 128, 256, 8, 272, 4096, 472, 4096],[64, 64, 16, 64, 256, 4096, 256, 64, 16, 272, 136, 4096, 4096],5120⟩,
.cycle 12 39 true (0),
.last 36 (5,true),
.cycle 18 23 true (1),
.cycle 18 19 true (1),
.cycle 33 3 true (5),
.cycle 18 21 true (1),
.cycle 17 19 true (1),
.last 36 (5,true),
.cycle 11 25 true (0),
.cycle 29 9 true (3),
.cycle 29 7 true (3),
.cycle 23 13 true (1),
.cycle 16 31 true (1),
.last 36 (5,true),
.cycle 16 21 true (1),
.cycle 18 19 true (1),
.cycle 33 3 true (5),
.cycle 29 9 true (3),
.cycle 16 22 true (1),
.last 36 (5,true)]))
theorem c10_00_17 : canonicalCheck 89 p10_00_17 6 t10_00_17 = true := by decide +kernel
theorem nr10_00_17 : canonicalResiduals p10_00_17 6 t10_00_17 = [] := by decide +kernel
abbrev p10_00_18 := refine p10_00 (4,false) (some ⟨true,true,0⟩)
def t10_00_18 : PartialAudit := .closed (.cycle 18 17 true (1))
theorem c10_00_18 : canonicalCheck 89 p10_00_18 5 t10_00_18 = true := by decide +kernel
theorem nr10_00_18 : canonicalResiduals p10_00_18 5 t10_00_18 = [] := by decide +kernel
abbrev p10_00_19 := refine p10_00 (4,false) (some ⟨true,true,1⟩)
def t10_00_19 : PartialAudit := .closed (.cycle 1 34 true (-1))
theorem c10_00_19 : canonicalCheck 89 p10_00_19 5 t10_00_19 = true := by decide +kernel
theorem nr10_00_19 : canonicalResiduals p10_00_19 5 t10_00_19 = [] := by decide +kernel
abbrev p10_00_20 := refine p10_00 (4,false) (some ⟨true,true,2⟩)
def t10_00_20 : PartialAudit := .closed (.cycle 29 13 true (3))
theorem c10_00_20 : canonicalCheck 89 p10_00_20 5 t10_00_20 = true := by decide +kernel
theorem nr10_00_20 : canonicalResiduals p10_00_20 5 t10_00_20 = [] := by decide +kernel
abbrev p10_00_21 := refine p10_00 (4,false) (some ⟨true,true,3⟩)
def t10_00_21 : PartialAudit := .closed (.cycle 16 24 true (1))
theorem c10_00_21 : canonicalCheck 89 p10_00_21 5 t10_00_21 = true := by decide +kernel
theorem nr10_00_21 : canonicalResiduals p10_00_21 5 t10_00_21 = [] := by decide +kernel
abbrev p10_00_22 := refine p10_00 (4,false) (some ⟨true,true,4⟩)
def t10_00_22 : PartialAudit := .closed (.cycle 34 1 true (6))
theorem c10_00_22 : canonicalCheck 89 p10_00_22 5 t10_00_22 = true := by decide +kernel
theorem nr10_00_22 : canonicalResiduals p10_00_22 5 t10_00_22 = [] := by decide +kernel
abbrev p10_00_23 := refine p10_00 (4,false) (some ⟨true,true,5⟩)
def t10_00_23 : PartialAudit := .closed (.split 35 (5,false) (byMove [
.cycle 18 23 true (1),
.cycle 18 19 true (1),
.cycle 33 3 true (5),
.cycle 18 21 true (1),
.cycle 17 19 true (1),
.last 36 (5,true),
.cycle 0 36 true (-1),
.cycle 29 15 true (3),
.cycle 8 32 true (-1),
.cycle 29 13 true (3),
.cycle 34 2 true (6),
.cycle 35 1 true (7),
.cycle 16 26 true (1),
.cycle 0 40 true (-1),
.cycle 0 38 true (-1),
.cycle 16 24 true (1),
.cycle 30 6 true (3),
.last 36 (5,true),
.cycle 18 18 true (1),
.cycle 19 17 true (1),
.cycle 2 34 true (-1),
.cycle 29 15 true (3),
.cycle 34 2 true (6),
.cycle 35 1 true (7)]))
theorem c10_00_23 : canonicalCheck 89 p10_00_23 6 t10_00_23 = true := by decide +kernel
theorem nr10_00_23 : canonicalResiduals p10_00_23 6 t10_00_23 = [] := by decide +kernel
def k10_00 : Move → PartialAudit := byPartialMove [t10_00_00,t10_00_01,t10_00_02,t10_00_03,t10_00_04,t10_00_05,t10_00_06,t10_00_07,t10_00_08,t10_00_09,t10_00_10,t10_00_11,t10_00_12,t10_00_13,t10_00_14,t10_00_15,t10_00_16,t10_00_17,t10_00_18,t10_00_19,t10_00_20,t10_00_21,t10_00_22,t10_00_23]
def t10_00 : PartialAudit := .split 34 (4,false) k10_00
theorem q10_00 : zipQueryOK 89 p10_00 34 (4,false) = true := by decide
theorem ck10_00 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_00 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_00 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_00_00
  · exact c10_00_06
  · exact c10_00_12
  · exact c10_00_18
  · exact c10_00_01
  · exact c10_00_07
  · exact c10_00_13
  · exact c10_00_19
  · exact c10_00_02
  · exact c10_00_08
  · exact c10_00_14
  · exact c10_00_20
  · exact c10_00_03
  · exact c10_00_09
  · exact c10_00_15
  · exact c10_00_21
  · exact c10_00_04
  · exact c10_00_10
  · exact c10_00_16
  · exact c10_00_22
  · exact c10_00_05
  · exact c10_00_11
  · exact c10_00_17
  · exact c10_00_23
theorem c10_00 : canonicalCheck 89 p10_00 5 t10_00 = true := by
  simp only [t10_00,canonicalCheck,q10_00,Bool.true_and]
  exact allMoves_of _ ck10_00
theorem nr10_00 : canonicalResiduals p10_00 5 t10_00 = [] := by
  unfold t10_00
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_00_00
  · exact nr10_00_06
  · exact nr10_00_12
  · exact nr10_00_18
  · exact nr10_00_01
  · exact nr10_00_07
  · exact nr10_00_13
  · exact nr10_00_19
  · exact nr10_00_02
  · exact nr10_00_08
  · exact nr10_00_14
  · exact nr10_00_20
  · exact nr10_00_03
  · exact nr10_00_09
  · exact nr10_00_15
  · exact nr10_00_21
  · exact nr10_00_04
  · exact nr10_00_10
  · exact nr10_00_16
  · exact nr10_00_22
  · exact nr10_00_05
  · exact nr10_00_11
  · exact nr10_00_17
  · exact nr10_00_23
abbrev p10_01 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,false,1⟩)
def t10_01 : PartialAudit := .closed (.cycle 22 22 true (0))
theorem c10_01 : canonicalCheck 89 p10_01 5 t10_01 = true := by decide +kernel
theorem nr10_01 : canonicalResiduals p10_01 5 t10_01 = [] := by decide +kernel
abbrev p10_02 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,false,2⟩)
def t10_02 : PartialAudit := .closed (.cycle 8 9 false (1))
theorem c10_02 : canonicalCheck 89 p10_02 5 t10_02 = true := by decide +kernel
theorem nr10_02 : canonicalResiduals p10_02 5 t10_02 = [] := by decide +kernel
abbrev p10_03 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,false,3⟩)
def t10_03 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c10_03 : canonicalCheck 89 p10_03 5 t10_03 = true := by decide +kernel
theorem nr10_03 : canonicalResiduals p10_03 5 t10_03 = [] := by decide +kernel
abbrev p10_04 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,false,4⟩)
abbrev p10_04_00 := refine p10_04 (4,false) (some ⟨false,false,0⟩)
def t10_04_00 : PartialAudit := .closed (.cycle 0 33 false (3))
theorem c10_04_00 : canonicalCheck 89 p10_04_00 5 t10_04_00 = true := by decide +kernel
theorem nr10_04_00 : canonicalResiduals p10_04_00 5 t10_04_00 = [] := by decide +kernel
abbrev p10_04_01 := refine p10_04 (4,false) (some ⟨false,false,1⟩)
def t10_04_01 : PartialAudit := .closed (.cycle 23 20 true (0))
theorem c10_04_01 : canonicalCheck 89 p10_04_01 5 t10_04_01 = true := by decide +kernel
theorem nr10_04_01 : canonicalResiduals p10_04_01 5 t10_04_01 = [] := by decide +kernel
abbrev p10_04_02 := refine p10_04 (4,false) (some ⟨false,false,2⟩)
def t10_04_02 : PartialAudit := .closed (.cycle 18 1 false (0))
theorem c10_04_02 : canonicalCheck 89 p10_04_02 5 t10_04_02 = true := by decide +kernel
theorem nr10_04_02 : canonicalResiduals p10_04_02 5 t10_04_02 = [] := by decide +kernel
abbrev p10_04_03 := refine p10_04 (4,false) (some ⟨false,false,3⟩)
def t10_04_03 : PartialAudit := .closed (.cycle 11 26 false (3))
theorem c10_04_03 : canonicalCheck 89 p10_04_03 5 t10_04_03 = true := by decide +kernel
theorem nr10_04_03 : canonicalResiduals p10_04_03 5 t10_04_03 = [] := by decide +kernel
abbrev p10_04_04 := refine p10_04 (4,false) (some ⟨false,false,4⟩)
def t10_04_04 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c10_04_04 : canonicalCheck 89 p10_04_04 5 t10_04_04 = true := by decide +kernel
theorem nr10_04_04 : canonicalResiduals p10_04_04 5 t10_04_04 = [] := by decide +kernel
abbrev p10_04_05 := refine p10_04 (4,false) (some ⟨false,false,5⟩)
def t10_04_05 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 0 16 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 0 22 true (-1),
.cycle 30 26 true (1),
.cycle 17 1 false (1),
.cycle 16 1 false (0),
.last 17 (5,false),
.last 16 (5,false),
.last 35 (5,false),
.last 19 (5,false),
.last 33 (5,false),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.last 43 (5,false),
.cycle 26 26 true (-1),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.cycle 14 2 true (-1),
.last 16 (5,false)]))
theorem c10_04_05 : canonicalCheck 89 p10_04_05 6 t10_04_05 = true := by decide +kernel
theorem nr10_04_05 : canonicalResiduals p10_04_05 6 t10_04_05 = [] := by decide +kernel
abbrev p10_04_06 := refine p10_04 (4,false) (some ⟨false,true,0⟩)
def t10_04_06 : PartialAudit := .closed (.cycle 0 21 true (-1))
theorem c10_04_06 : canonicalCheck 89 p10_04_06 5 t10_04_06 = true := by decide +kernel
theorem nr10_04_06 : canonicalResiduals p10_04_06 5 t10_04_06 = [] := by decide +kernel
abbrev p10_04_07 := refine p10_04 (4,false) (some ⟨false,true,1⟩)
def t10_04_07 : PartialAudit := .closed (.cycle 18 14 true (2))
theorem c10_04_07 : canonicalCheck 89 p10_04_07 5 t10_04_07 = true := by decide +kernel
theorem nr10_04_07 : canonicalResiduals p10_04_07 5 t10_04_07 = [] := by decide +kernel
abbrev p10_04_08 := refine p10_04 (4,false) (some ⟨false,true,2⟩)
def t10_04_08 : PartialAudit := .closed (.cycle 8 19 true (-1))
theorem c10_04_08 : canonicalCheck 89 p10_04_08 5 t10_04_08 = true := by decide +kernel
theorem nr10_04_08 : canonicalResiduals p10_04_08 5 t10_04_08 = [] := by decide +kernel
abbrev p10_04_09 := refine p10_04 (4,false) (some ⟨false,true,3⟩)
def t10_04_09 : PartialAudit := .closed (.cycle 8 9 false (1))
theorem c10_04_09 : canonicalCheck 89 p10_04_09 5 t10_04_09 = true := by decide +kernel
theorem nr10_04_09 : canonicalResiduals p10_04_09 5 t10_04_09 = [] := by decide +kernel
abbrev p10_04_10 := refine p10_04 (4,false) (some ⟨false,true,4⟩)
def t10_04_10 : PartialAudit := .closed (.cycle 20 1 true (2))
theorem c10_04_10 : canonicalCheck 89 p10_04_10 5 t10_04_10 = true := by decide +kernel
theorem nr10_04_10 : canonicalResiduals p10_04_10 5 t10_04_10 = [] := by decide +kernel
abbrev p10_04_11 := refine p10_04 (4,false) (some ⟨false,true,5⟩)
def t10_04_11 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 44 true (-1),
.cycle 26 26 true (0),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.cycle 14 2 true (0),
.last 17 (5,true),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.far false 2 ⟨0,[0, 1, 0, 0],[128, 256, 8, 341, 32, 4, 2, 4, 8, 341, 32, 4, 4096],[341, 64, 16, 341, 341, 4096, 341, 1, 16, 341, 170, 4096, 4096],4096⟩,
.cycle 8 19 true (-1),
.cycle 20 2 true (2),
.last 16 (5,true),
.cycle 9 34 true (-1),
.cycle 24 4 true (2),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 17 (5,true),
.last 17 (5,true),
.cycle 11 26 true (0),
.cycle 1 21 true (-1),
.cycle 18 14 true (2),
.cycle 30 9 true (1),
.last 21 (5,true),
.last 16 (5,true)]))
theorem c10_04_11 : canonicalCheck 89 p10_04_11 6 t10_04_11 = true := by decide +kernel
theorem nr10_04_11 : canonicalResiduals p10_04_11 6 t10_04_11 = [] := by decide +kernel
abbrev p10_04_12 := refine p10_04 (4,false) (some ⟨true,false,0⟩)
def t10_04_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c10_04_12 : canonicalCheck 89 p10_04_12 5 t10_04_12 = true := by decide +kernel
theorem nr10_04_12 : canonicalResiduals p10_04_12 5 t10_04_12 = [] := by decide +kernel
abbrev p10_04_13 := refine p10_04 (4,false) (some ⟨true,false,1⟩)
def t10_04_13 : PartialAudit := .closed (.cycle 85 3 true (-4))
theorem c10_04_13 : canonicalCheck 89 p10_04_13 5 t10_04_13 = true := by decide +kernel
theorem nr10_04_13 : canonicalResiduals p10_04_13 5 t10_04_13 = [] := by decide +kernel
abbrev p10_04_14 := refine p10_04 (4,false) (some ⟨true,false,2⟩)
def t10_04_14 : PartialAudit := .closed (.cycle 11 38 false (3))
theorem c10_04_14 : canonicalCheck 89 p10_04_14 5 t10_04_14 = true := by decide +kernel
theorem nr10_04_14 : canonicalResiduals p10_04_14 5 t10_04_14 = [] := by decide +kernel
abbrev p10_04_15 := refine p10_04 (4,false) (some ⟨true,false,3⟩)
def t10_04_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c10_04_15 : canonicalCheck 89 p10_04_15 5 t10_04_15 = true := by decide +kernel
theorem nr10_04_15 : canonicalResiduals p10_04_15 5 t10_04_15 = [] := by decide +kernel
abbrev p10_04_16 := refine p10_04 (4,false) (some ⟨true,false,4⟩)
def t10_04_16 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c10_04_16 : canonicalCheck 89 p10_04_16 5 t10_04_16 = true := by decide +kernel
theorem nr10_04_16 : canonicalResiduals p10_04_16 5 t10_04_16 = [] := by decide +kernel
abbrev p10_04_17 := refine p10_04 (4,false) (some ⟨true,false,5⟩)
def t10_04_17 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 20 (5,false),
.cycle 28 26 true (0),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 31 30 true (1),
.last 35 (5,false),
.last 18 (5,false),
.cycle 27 26 true (1),
.last 18 (5,false),
.last 17 (5,false),
.cycle 9 7 false (1),
.cycle 12 5 false (1),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.last 20 (5,false),
.cycle 24 22 true (1),
.last 18 (5,false),
.cycle 5 11 false (1),
.last 19 (5,false),
.last 17 (5,false)]))
theorem c10_04_17 : canonicalCheck 89 p10_04_17 6 t10_04_17 = true := by decide +kernel
theorem nr10_04_17 : canonicalResiduals p10_04_17 6 t10_04_17 = [] := by decide +kernel
abbrev p10_04_18 := refine p10_04 (4,false) (some ⟨true,true,0⟩)
def t10_04_18 : PartialAudit := .closed (.cycle 21 18 true (2))
theorem c10_04_18 : canonicalCheck 89 p10_04_18 5 t10_04_18 = true := by decide +kernel
theorem nr10_04_18 : canonicalResiduals p10_04_18 5 t10_04_18 = [] := by decide +kernel
abbrev p10_04_19 := refine p10_04 (4,false) (some ⟨true,true,1⟩)
def t10_04_19 : PartialAudit := .closed (.cycle 1 34 true (-1))
theorem c10_04_19 : canonicalCheck 89 p10_04_19 5 t10_04_19 = true := by decide +kernel
theorem nr10_04_19 : canonicalResiduals p10_04_19 5 t10_04_19 = [] := by decide +kernel
abbrev p10_04_20 := refine p10_04 (4,false) (some ⟨true,true,2⟩)
def t10_04_20 : PartialAudit := .closed (.cycle 23 22 true (0))
theorem c10_04_20 : canonicalCheck 89 p10_04_20 5 t10_04_20 = true := by decide +kernel
theorem nr10_04_20 : canonicalResiduals p10_04_20 5 t10_04_20 = [] := by decide +kernel
abbrev p10_04_21 := refine p10_04 (4,false) (some ⟨true,true,3⟩)
def t10_04_21 : PartialAudit := .closed (.cycle 4 11 false (2))
theorem c10_04_21 : canonicalCheck 89 p10_04_21 5 t10_04_21 = true := by decide +kernel
theorem nr10_04_21 : canonicalResiduals p10_04_21 5 t10_04_21 = [] := by decide +kernel
abbrev p10_04_22 := refine p10_04 (4,false) (some ⟨true,true,4⟩)
def t10_04_22 : PartialAudit := .closed (.cycle 31 1 true (-3))
theorem c10_04_22 : canonicalCheck 89 p10_04_22 5 t10_04_22 = true := by decide +kernel
theorem nr10_04_22 : canonicalResiduals p10_04_22 5 t10_04_22 = [] := by decide +kernel
abbrev p10_04_23 := refine p10_04 (4,false) (some ⟨true,true,5⟩)
def t10_04_23 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 11 52 false (3),
.cycle 24 22 true (2),
.last 18 (5,true),
.cycle 5 11 false (1),
.cycle 17 3 false (-1),
.last 16 (5,true),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.cycle 8 16 true (-1),
.cycle 24 22 true (0),
.cycle 20 2 true (2),
.last 16 (5,true),
.cycle 6 15 false (1),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (1),
.cycle 17 3 false (-1),
.last 16 (5,true),
.cycle 11 26 true (0),
.cycle 22 18 true (2),
.cycle 2 34 true (-1),
.cycle 11 6 true (0),
.last 25 (5,true),
.last 16 (5,true)]))
theorem c10_04_23 : canonicalCheck 89 p10_04_23 6 t10_04_23 = true := by decide +kernel
theorem nr10_04_23 : canonicalResiduals p10_04_23 6 t10_04_23 = [] := by decide +kernel
def k10_04 : Move → PartialAudit := byPartialMove [t10_04_00,t10_04_01,t10_04_02,t10_04_03,t10_04_04,t10_04_05,t10_04_06,t10_04_07,t10_04_08,t10_04_09,t10_04_10,t10_04_11,t10_04_12,t10_04_13,t10_04_14,t10_04_15,t10_04_16,t10_04_17,t10_04_18,t10_04_19,t10_04_20,t10_04_21,t10_04_22,t10_04_23]
def t10_04 : PartialAudit := .split 14 (4,false) k10_04
theorem q10_04 : zipQueryOK 89 p10_04 14 (4,false) = true := by decide
theorem ck10_04 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_04 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_04 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_04_00
  · exact c10_04_06
  · exact c10_04_12
  · exact c10_04_18
  · exact c10_04_01
  · exact c10_04_07
  · exact c10_04_13
  · exact c10_04_19
  · exact c10_04_02
  · exact c10_04_08
  · exact c10_04_14
  · exact c10_04_20
  · exact c10_04_03
  · exact c10_04_09
  · exact c10_04_15
  · exact c10_04_21
  · exact c10_04_04
  · exact c10_04_10
  · exact c10_04_16
  · exact c10_04_22
  · exact c10_04_05
  · exact c10_04_11
  · exact c10_04_17
  · exact c10_04_23
theorem c10_04 : canonicalCheck 89 p10_04 5 t10_04 = true := by
  simp only [t10_04,canonicalCheck,q10_04,Bool.true_and]
  exact allMoves_of _ ck10_04
theorem nr10_04 : canonicalResiduals p10_04 5 t10_04 = [] := by
  unfold t10_04
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_04_00
  · exact nr10_04_06
  · exact nr10_04_12
  · exact nr10_04_18
  · exact nr10_04_01
  · exact nr10_04_07
  · exact nr10_04_13
  · exact nr10_04_19
  · exact nr10_04_02
  · exact nr10_04_08
  · exact nr10_04_14
  · exact nr10_04_20
  · exact nr10_04_03
  · exact nr10_04_09
  · exact nr10_04_15
  · exact nr10_04_21
  · exact nr10_04_04
  · exact nr10_04_10
  · exact nr10_04_16
  · exact nr10_04_22
  · exact nr10_04_05
  · exact nr10_04_11
  · exact nr10_04_17
  · exact nr10_04_23
end BB6.Agent19Raw40.Raw40C1LC1RA
