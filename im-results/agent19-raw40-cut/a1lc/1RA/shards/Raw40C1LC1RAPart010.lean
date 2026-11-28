import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p10_13 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,false,1⟩)
abbrev p10_13_00 := refine p10_13 (4,false) (some ⟨false,false,0⟩)
def t10_13_00 : PartialAudit := .closed (.cycle 12 21 true (0))
theorem c10_13_00 : canonicalCheck 89 p10_13_00 5 t10_13_00 = true := by decide +kernel
theorem nr10_13_00 : canonicalResiduals p10_13_00 5 t10_13_00 = [] := by decide +kernel
abbrev p10_13_01 := refine p10_13 (4,false) (some ⟨false,false,1⟩)
def t10_13_01 : PartialAudit := .closed (.cycle 12 20 true (0))
theorem c10_13_01 : canonicalCheck 89 p10_13_01 5 t10_13_01 = true := by decide +kernel
theorem nr10_13_01 : canonicalResiduals p10_13_01 5 t10_13_01 = [] := by decide +kernel
abbrev p10_13_02 := refine p10_13 (4,false) (some ⟨false,false,2⟩)
def t10_13_02 : PartialAudit := .closed (.cycle 12 19 true (0))
theorem c10_13_02 : canonicalCheck 89 p10_13_02 5 t10_13_02 = true := by decide +kernel
theorem nr10_13_02 : canonicalResiduals p10_13_02 5 t10_13_02 = [] := by decide +kernel
abbrev p10_13_03 := refine p10_13 (4,false) (some ⟨false,false,3⟩)
def t10_13_03 : PartialAudit := .closed (.cycle 11 14 true (0))
theorem c10_13_03 : canonicalCheck 89 p10_13_03 5 t10_13_03 = true := by decide +kernel
theorem nr10_13_03 : canonicalResiduals p10_13_03 5 t10_13_03 = [] := by decide +kernel
abbrev p10_13_04 := refine p10_13 (4,false) (some ⟨false,false,4⟩)
def t10_13_04 : PartialAudit := .closed (.cycle 46 5 false (1))
theorem c10_13_04 : canonicalCheck 89 p10_13_04 5 t10_13_04 = true := by decide +kernel
theorem nr10_13_04 : canonicalResiduals p10_13_04 5 t10_13_04 = [] := by decide +kernel
abbrev p10_13_05 := refine p10_13 (4,false) (some ⟨false,false,5⟩)
def t10_13_05 : PartialAudit := .closed (.split 23 (5,false) (byMove [
.cycle 18 55 false (4),
.cycle 12 23 true (0),
.cycle 37 1 false (-1),
.cycle 40 13 false (2),
.cycle 46 5 false (1),
.last 24 (5,true),
.cycle 0 24 true (-1),
.cycle 15 17 true (1),
.cycle 12 24 true (0),
.cycle 12 19 true (0),
.cycle 22 2 true (3),
.cycle 23 1 true (3),
.cycle 15 10 true (1),
.cycle 18 8 true (2),
.cycle 18 6 true (2),
.cycle 11 14 true (0),
.cycle 15 12 true (1),
.last 24 (5,true),
.cycle 12 22 true (0),
.cycle 12 21 true (0),
.cycle 12 20 true (0),
.cycle 11 15 true (0),
.last 25 (5,true),
.cycle 23 1 true (3)]))
theorem c10_13_05 : canonicalCheck 89 p10_13_05 6 t10_13_05 = true := by decide +kernel
theorem nr10_13_05 : canonicalResiduals p10_13_05 6 t10_13_05 = [] := by decide +kernel
abbrev p10_13_06 := refine p10_13 (4,false) (some ⟨false,true,0⟩)
def t10_13_06 : PartialAudit := .closed (.cycle 0 23 true (-1))
theorem c10_13_06 : canonicalCheck 89 p10_13_06 5 t10_13_06 = true := by decide +kernel
theorem nr10_13_06 : canonicalResiduals p10_13_06 5 t10_13_06 = [] := by decide +kernel
abbrev p10_13_07 := refine p10_13 (4,false) (some ⟨false,true,1⟩)
def t10_13_07 : PartialAudit := .closed (.cycle 15 16 true (1))
theorem c10_13_07 : canonicalCheck 89 p10_13_07 5 t10_13_07 = true := by decide +kernel
theorem nr10_13_07 : canonicalResiduals p10_13_07 5 t10_13_07 = [] := by decide +kernel
abbrev p10_13_08 := refine p10_13 (4,false) (some ⟨false,true,2⟩)
def t10_13_08 : PartialAudit := .closed (.cycle 12 27 true (0))
theorem c10_13_08 : canonicalCheck 89 p10_13_08 5 t10_13_08 = true := by decide +kernel
theorem nr10_13_08 : canonicalResiduals p10_13_08 5 t10_13_08 = [] := by decide +kernel
abbrev p10_13_09 := refine p10_13 (4,false) (some ⟨false,true,3⟩)
def t10_13_09 : PartialAudit := .closed (.cycle 12 22 true (0))
theorem c10_13_09 : canonicalCheck 89 p10_13_09 5 t10_13_09 = true := by decide +kernel
theorem nr10_13_09 : canonicalResiduals p10_13_09 5 t10_13_09 = [] := by decide +kernel
abbrev p10_13_10 := refine p10_13 (4,false) (some ⟨false,true,4⟩)
def t10_13_10 : PartialAudit := .closed (.cycle 22 1 true (4))
theorem c10_13_10 : canonicalCheck 89 p10_13_10 5 t10_13_10 = true := by decide +kernel
theorem nr10_13_10 : canonicalResiduals p10_13_10 5 t10_13_10 = [] := by decide +kernel
abbrev p10_13_11 := refine p10_13 (4,false) (some ⟨false,true,5⟩)
def t10_13_11 : PartialAudit := .closed (.split 23 (5,false) (byMove [
.cycle 0 24 true (-1),
.cycle 15 17 true (1),
.cycle 12 24 true (0),
.cycle 12 19 true (0),
.cycle 22 2 true (4),
.last 26 (5,true),
.cycle 0 24 true (-1),
.cycle 15 17 true (1),
.cycle 12 32 true (0),
.cycle 12 27 true (0),
.cycle 22 2 true (4),
.cycle 23 1 true (5),
.cycle 12 24 true (0),
.cycle 20 4 true (2),
.cycle 12 26 true (0),
.cycle 12 22 true (0),
.last 25 (5,true),
.last 26 (5,true),
.cycle 12 22 true (0),
.cycle 1 23 true (-1),
.cycle 15 16 true (1),
.cycle 18 11 true (2),
.cycle 22 2 true (4),
.cycle 23 1 true (5)]))
theorem c10_13_11 : canonicalCheck 89 p10_13_11 6 t10_13_11 = true := by decide +kernel
theorem nr10_13_11 : canonicalResiduals p10_13_11 6 t10_13_11 = [] := by decide +kernel
abbrev p10_13_12 := refine p10_13 (4,false) (some ⟨true,false,0⟩)
def t10_13_12 : PartialAudit := .closed (.cycle 12 23 true (0))
theorem c10_13_12 : canonicalCheck 89 p10_13_12 5 t10_13_12 = true := by decide +kernel
theorem nr10_13_12 : canonicalResiduals p10_13_12 5 t10_13_12 = [] := by decide +kernel
abbrev p10_13_13 := refine p10_13 (4,false) (some ⟨true,false,1⟩)
def t10_13_13 : PartialAudit := .closed (.cycle 20 3 true (2))
theorem c10_13_13 : canonicalCheck 89 p10_13_13 5 t10_13_13 = true := by decide +kernel
theorem nr10_13_13 : canonicalResiduals p10_13_13 5 t10_13_13 = [] := by decide +kernel
abbrev p10_13_14 := refine p10_13 (4,false) (some ⟨true,false,2⟩)
def t10_13_14 : PartialAudit := .closed (.cycle 12 25 true (0))
theorem c10_13_14 : canonicalCheck 89 p10_13_14 5 t10_13_14 = true := by decide +kernel
theorem nr10_13_14 : canonicalResiduals p10_13_14 5 t10_13_14 = [] := by decide +kernel
abbrev p10_13_15 := refine p10_13 (4,false) (some ⟨true,false,3⟩)
def t10_13_15 : PartialAudit := .closed (.cycle 12 17 true (0))
theorem c10_13_15 : canonicalCheck 89 p10_13_15 5 t10_13_15 = true := by decide +kernel
theorem nr10_13_15 : canonicalResiduals p10_13_15 5 t10_13_15 = [] := by decide +kernel
abbrev p10_13_16 := refine p10_13 (4,false) (some ⟨true,false,4⟩)
def t10_13_16 : PartialAudit := .closed (.cycle 10 15 true (0))
theorem c10_13_16 : canonicalCheck 89 p10_13_16 5 t10_13_16 = true := by decide +kernel
theorem nr10_13_16 : canonicalResiduals p10_13_16 5 t10_13_16 = [] := by decide +kernel
abbrev p10_13_17 := refine p10_13 (4,false) (some ⟨true,false,5⟩)
def t10_13_17 : PartialAudit := .closed (.split 23 (5,false) (byMove [
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 80, 256, 128, 256, 8, 16, 4096, 208, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 16, 4096, 4096],5120⟩,
.cycle 12 25 true (0),
.cycle 37 1 false (-1),
.cycle 40 13 false (2),
.cycle 46 5 false (1),
.last 24 (5,true),
.cycle 12 27 true (0),
.cycle 12 23 true (0),
.cycle 21 3 true (3),
.cycle 12 25 true (0),
.cycle 19 5 true (2),
.last 24 (5,true),
.cycle 11 13 true (0),
.cycle 15 11 true (1),
.cycle 15 9 true (1),
.cycle 12 17 true (0),
.cycle 10 15 true (0),
.last 24 (5,true),
.cycle 18 7 true (2),
.cycle 12 23 true (0),
.cycle 21 3 true (3),
.cycle 15 11 true (1),
.cycle 18 9 true (2),
.last 24 (5,true)]))
theorem c10_13_17 : canonicalCheck 89 p10_13_17 6 t10_13_17 = true := by decide +kernel
theorem nr10_13_17 : canonicalResiduals p10_13_17 6 t10_13_17 = [] := by decide +kernel
abbrev p10_13_18 := refine p10_13 (4,false) (some ⟨true,true,0⟩)
def t10_13_18 : PartialAudit := .closed (.cycle 12 21 true (0))
theorem c10_13_18 : canonicalCheck 89 p10_13_18 5 t10_13_18 = true := by decide +kernel
theorem nr10_13_18 : canonicalResiduals p10_13_18 5 t10_13_18 = [] := by decide +kernel
abbrev p10_13_19 := refine p10_13 (4,false) (some ⟨true,true,1⟩)
def t10_13_19 : PartialAudit := .closed (.cycle 1 22 true (-1))
theorem c10_13_19 : canonicalCheck 89 p10_13_19 5 t10_13_19 = true := by decide +kernel
theorem nr10_13_19 : canonicalResiduals p10_13_19 5 t10_13_19 = [] := by decide +kernel
abbrev p10_13_20 := refine p10_13 (4,false) (some ⟨true,true,2⟩)
def t10_13_20 : PartialAudit := .closed (.cycle 15 15 true (1))
theorem c10_13_20 : canonicalCheck 89 p10_13_20 5 t10_13_20 = true := by decide +kernel
theorem nr10_13_20 : canonicalResiduals p10_13_20 5 t10_13_20 = [] := by decide +kernel
abbrev p10_13_21 := refine p10_13 (4,false) (some ⟨true,true,3⟩)
def t10_13_21 : PartialAudit := .closed (.cycle 18 10 true (2))
theorem c10_13_21 : canonicalCheck 89 p10_13_21 5 t10_13_21 = true := by decide +kernel
theorem nr10_13_21 : canonicalResiduals p10_13_21 5 t10_13_21 = [] := by decide +kernel
abbrev p10_13_22 := refine p10_13 (4,false) (some ⟨true,true,4⟩)
def t10_13_22 : PartialAudit := .closed (.cycle 22 1 true (4))
theorem c10_13_22 : canonicalCheck 89 p10_13_22 5 t10_13_22 = true := by decide +kernel
theorem nr10_13_22 : canonicalResiduals p10_13_22 5 t10_13_22 = [] := by decide +kernel
abbrev p10_13_23 := refine p10_13 (4,false) (some ⟨true,true,5⟩)
def t10_13_23 : PartialAudit := .closed (.split 23 (5,false) (byMove [
.cycle 12 27 true (0),
.cycle 12 23 true (0),
.cycle 21 3 true (3),
.cycle 12 25 true (0),
.cycle 19 5 true (2),
.last 24 (5,true),
.cycle 0 24 true (-1),
.cycle 15 17 true (1),
.cycle 8 20 true (-1),
.cycle 15 15 true (1),
.cycle 22 2 true (4),
.cycle 23 1 true (5),
.cycle 18 12 true (2),
.cycle 18 8 true (2),
.cycle 18 6 true (2),
.cycle 18 10 true (2),
.cycle 16 8 true (1),
.last 24 (5,true),
.cycle 12 22 true (0),
.cycle 12 21 true (0),
.cycle 2 22 true (-1),
.cycle 15 17 true (1),
.cycle 22 2 true (4),
.cycle 23 1 true (5)]))
theorem c10_13_23 : canonicalCheck 89 p10_13_23 6 t10_13_23 = true := by decide +kernel
theorem nr10_13_23 : canonicalResiduals p10_13_23 6 t10_13_23 = [] := by decide +kernel
def k10_13 : Move → PartialAudit := byPartialMove [t10_13_00,t10_13_01,t10_13_02,t10_13_03,t10_13_04,t10_13_05,t10_13_06,t10_13_07,t10_13_08,t10_13_09,t10_13_10,t10_13_11,t10_13_12,t10_13_13,t10_13_14,t10_13_15,t10_13_16,t10_13_17,t10_13_18,t10_13_19,t10_13_20,t10_13_21,t10_13_22,t10_13_23]
def t10_13 : PartialAudit := .split 22 (4,false) k10_13
theorem q10_13 : zipQueryOK 89 p10_13 22 (4,false) = true := by decide
theorem ck10_13 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_13 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_13 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_13_00
  · exact c10_13_06
  · exact c10_13_12
  · exact c10_13_18
  · exact c10_13_01
  · exact c10_13_07
  · exact c10_13_13
  · exact c10_13_19
  · exact c10_13_02
  · exact c10_13_08
  · exact c10_13_14
  · exact c10_13_20
  · exact c10_13_03
  · exact c10_13_09
  · exact c10_13_15
  · exact c10_13_21
  · exact c10_13_04
  · exact c10_13_10
  · exact c10_13_16
  · exact c10_13_22
  · exact c10_13_05
  · exact c10_13_11
  · exact c10_13_17
  · exact c10_13_23
theorem c10_13 : canonicalCheck 89 p10_13 5 t10_13 = true := by
  simp only [t10_13,canonicalCheck,q10_13,Bool.true_and]
  exact allMoves_of _ ck10_13
theorem nr10_13 : canonicalResiduals p10_13 5 t10_13 = [] := by
  unfold t10_13
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_13_00
  · exact nr10_13_06
  · exact nr10_13_12
  · exact nr10_13_18
  · exact nr10_13_01
  · exact nr10_13_07
  · exact nr10_13_13
  · exact nr10_13_19
  · exact nr10_13_02
  · exact nr10_13_08
  · exact nr10_13_14
  · exact nr10_13_20
  · exact nr10_13_03
  · exact nr10_13_09
  · exact nr10_13_15
  · exact nr10_13_21
  · exact nr10_13_04
  · exact nr10_13_10
  · exact nr10_13_16
  · exact nr10_13_22
  · exact nr10_13_05
  · exact nr10_13_11
  · exact nr10_13_17
  · exact nr10_13_23
abbrev p10_14 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,false,2⟩)
def t10_14 : PartialAudit := .closed (.cycle 7 34 true (-1))
theorem c10_14 : canonicalCheck 89 p10_14 5 t10_14 = true := by decide +kernel
theorem nr10_14 : canonicalResiduals p10_14 5 t10_14 = [] := by decide +kernel
abbrev p10_15 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,false,3⟩)
def t10_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c10_15 : canonicalCheck 89 p10_15 5 t10_15 = true := by decide +kernel
theorem nr10_15 : canonicalResiduals p10_15 5 t10_15 = [] := by decide +kernel
abbrev p10_16 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,false,4⟩)
abbrev p10_16_00 := refine p10_16 (4,false) (some ⟨false,false,0⟩)
def t10_16_00 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 6, 64, 64],[17, 1, 16, 17, 17, 64, 64],96⟩)
theorem c10_16_00 : canonicalCheck 89 p10_16_00 5 t10_16_00 = true := by decide +kernel
theorem nr10_16_00 : canonicalResiduals p10_16_00 5 t10_16_00 = [] := by decide +kernel
abbrev p10_16_01 := refine p10_16 (4,false) (some ⟨false,false,1⟩)
def t10_16_01 : PartialAudit := .closed (.cycle 9 34 true (-1))
theorem c10_16_01 : canonicalCheck 89 p10_16_01 5 t10_16_01 = true := by decide +kernel
theorem nr10_16_01 : canonicalResiduals p10_16_01 5 t10_16_01 = [] := by decide +kernel
abbrev p10_16_02 := refine p10_16 (4,false) (some ⟨false,false,2⟩)
def t10_16_02 : PartialAudit := .closed (.cycle 18 1 false (0))
theorem c10_16_02 : canonicalCheck 89 p10_16_02 5 t10_16_02 = true := by decide +kernel
theorem nr10_16_02 : canonicalResiduals p10_16_02 5 t10_16_02 = [] := by decide +kernel
abbrev p10_16_03 := refine p10_16 (4,false) (some ⟨false,false,3⟩)
def t10_16_03 : PartialAudit := .closed (.cycle 29 1 false (-3))
theorem c10_16_03 : canonicalCheck 89 p10_16_03 5 t10_16_03 = true := by decide +kernel
theorem nr10_16_03 : canonicalResiduals p10_16_03 5 t10_16_03 = [] := by decide +kernel
abbrev p10_16_04 := refine p10_16 (4,false) (some ⟨false,false,4⟩)
def t10_16_04 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c10_16_04 : canonicalCheck 89 p10_16_04 5 t10_16_04 = true := by decide +kernel
theorem nr10_16_04 : canonicalResiduals p10_16_04 5 t10_16_04 = [] := by decide +kernel
abbrev p10_16_05 := refine p10_16 (4,false) (some ⟨false,false,5⟩)
def t10_16_05 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 31 (5,false),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 9 34 true (-1),
.last 29 (5,false),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 17 (5,false),
.last 16 (5,false),
.last 29 (5,false),
.last 19 (5,false),
.far false 5 ⟨0,[0, 1, 2, 3, 4, 4, 0, 1, 4, 4],[128, 256, 8, 262144, 1073741824, 1073741824, 524288, 1048576, 32768, 1074003968, 128, 1073741824, 33554432, 67108864, 134217728, 1074003968, 1073741824, 1073741824, 128, 256, 8, 262144, 1073741824, 1073741824, 33554432, 67108864, 134217728, 1090781248, 1107820672, 1073741824, 1073741824],[262144, 64, 16, 262144, 1073741824, 262144, 1073741824, 262144, 65536, 262144, 1073741824, 1073741824, 64, 16777216, 268435456, 64, 262144, 64, 262144, 64, 16, 1073741824, 1073741824, 262144, 1090781248, 16777216, 268435456, 1090781248, 1090781248, 1090781248, 1073741824],2144074610⟩,
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 9 34 true (-1),
.last 29 (5,false),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.cycle 14 2 true (-1),
.last 16 (5,false)]))
theorem c10_16_05 : canonicalCheck 89 p10_16_05 6 t10_16_05 = true := by decide +kernel
theorem nr10_16_05 : canonicalResiduals p10_16_05 6 t10_16_05 = [] := by decide +kernel
abbrev p10_16_06 := refine p10_16 (4,false) (some ⟨false,true,0⟩)
def t10_16_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c10_16_06 : canonicalCheck 89 p10_16_06 5 t10_16_06 = true := by decide +kernel
theorem nr10_16_06 : canonicalResiduals p10_16_06 5 t10_16_06 = [] := by decide +kernel
abbrev p10_16_07 := refine p10_16 (4,false) (some ⟨false,true,1⟩)
def t10_16_07 : PartialAudit := .closed (.cycle 10 26 true (0))
theorem c10_16_07 : canonicalCheck 89 p10_16_07 5 t10_16_07 = true := by decide +kernel
theorem nr10_16_07 : canonicalResiduals p10_16_07 5 t10_16_07 = [] := by decide +kernel
abbrev p10_16_08 := refine p10_16 (4,false) (some ⟨false,true,2⟩)
def t10_16_08 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 4, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c10_16_08 : canonicalCheck 89 p10_16_08 5 t10_16_08 = true := by decide +kernel
theorem nr10_16_08 : canonicalResiduals p10_16_08 5 t10_16_08 = [] := by decide +kernel
abbrev p10_16_09 := refine p10_16 (4,false) (some ⟨false,true,3⟩)
def t10_16_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c10_16_09 : canonicalCheck 89 p10_16_09 5 t10_16_09 = true := by decide +kernel
theorem nr10_16_09 : canonicalResiduals p10_16_09 5 t10_16_09 = [] := by decide +kernel
abbrev p10_16_10 := refine p10_16 (4,false) (some ⟨false,true,4⟩)
def t10_16_10 : PartialAudit := .closed (.cycle 13 2 true (0))
theorem c10_16_10 : canonicalCheck 89 p10_16_10 5 t10_16_10 = true := by decide +kernel
theorem nr10_16_10 : canonicalResiduals p10_16_10 5 t10_16_10 = [] := by decide +kernel
abbrev p10_16_11 := refine p10_16 (4,false) (some ⟨false,true,5⟩)
def t10_16_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 43 (5,false),
.cycle 26 26 true (0),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 17 (5,false),
.last 16 (5,false),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.last 45 (5,false),
.cycle 8 19 true (-1),
.last 23 (5,false),
.last 18 (5,false),
.cycle 9 34 true (-1),
.last 29 (5,false),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.cycle 14 2 true (0),
.last 16 (5,false),
.cycle 11 26 true (0),
.cycle 1 21 true (-1),
.last 33 (5,false),
.cycle 30 9 true (1),
.cycle 13 4 true (0),
.last 18 (5,false)]))
theorem c10_16_11 : canonicalCheck 89 p10_16_11 6 t10_16_11 = true := by decide +kernel
theorem nr10_16_11 : canonicalResiduals p10_16_11 6 t10_16_11 = [] := by decide +kernel
abbrev p10_16_12 := refine p10_16 (4,false) (some ⟨true,false,0⟩)
def t10_16_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c10_16_12 : canonicalCheck 89 p10_16_12 5 t10_16_12 = true := by decide +kernel
theorem nr10_16_12 : canonicalResiduals p10_16_12 5 t10_16_12 = [] := by decide +kernel
abbrev p10_16_13 := refine p10_16 (4,false) (some ⟨true,false,1⟩)
def t10_16_13 : PartialAudit := .closed (.cycle 12 9 false (1))
theorem c10_16_13 : canonicalCheck 89 p10_16_13 5 t10_16_13 = true := by decide +kernel
theorem nr10_16_13 : canonicalResiduals p10_16_13 5 t10_16_13 = [] := by decide +kernel
abbrev p10_16_14 := refine p10_16 (4,false) (some ⟨true,false,2⟩)
def t10_16_14 : PartialAudit := .closed (.cycle 7 11 false (1))
theorem c10_16_14 : canonicalCheck 89 p10_16_14 5 t10_16_14 = true := by decide +kernel
theorem nr10_16_14 : canonicalResiduals p10_16_14 5 t10_16_14 = [] := by decide +kernel
abbrev p10_16_15 := refine p10_16 (4,false) (some ⟨true,false,3⟩)
def t10_16_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c10_16_15 : canonicalCheck 89 p10_16_15 5 t10_16_15 = true := by decide +kernel
theorem nr10_16_15 : canonicalResiduals p10_16_15 5 t10_16_15 = [] := by decide +kernel
abbrev p10_16_16 := refine p10_16 (4,false) (some ⟨true,false,4⟩)
def t10_16_16 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c10_16_16 : canonicalCheck 89 p10_16_16 5 t10_16_16 = true := by decide +kernel
theorem nr10_16_16 : canonicalResiduals p10_16_16 5 t10_16_16 = [] := by decide +kernel
abbrev p10_16_17 := refine p10_16 (4,false) (some ⟨true,false,5⟩)
def t10_16_17 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 38 (5,false),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.cycle 6 10 true (-1),
.last 21 (5,false),
.last 19 (5,false),
.cycle 8 8 true (-1),
.last 18 (5,false),
.last 20 (5,false),
.cycle 9 7 false (1),
.cycle 12 5 false (1),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 17 (5,false),
.last 16 (5,false),
.last 20 (5,false),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.last 19 (5,false),
.last 20 (5,false)]))
theorem c10_16_17 : canonicalCheck 89 p10_16_17 6 t10_16_17 = true := by decide +kernel
theorem nr10_16_17 : canonicalResiduals p10_16_17 6 t10_16_17 = [] := by decide +kernel
abbrev p10_16_18 := refine p10_16 (4,false) (some ⟨true,true,0⟩)
def t10_16_18 : PartialAudit := .closed (.cycle 11 4 true (0))
theorem c10_16_18 : canonicalCheck 89 p10_16_18 5 t10_16_18 = true := by decide +kernel
theorem nr10_16_18 : canonicalResiduals p10_16_18 5 t10_16_18 = [] := by decide +kernel
abbrev p10_16_19 := refine p10_16 (4,false) (some ⟨true,true,1⟩)
def t10_16_19 : PartialAudit := .closed (.cycle 10 26 true (0))
theorem c10_16_19 : canonicalCheck 89 p10_16_19 5 t10_16_19 = true := by decide +kernel
theorem nr10_16_19 : canonicalResiduals p10_16_19 5 t10_16_19 = [] := by decide +kernel
abbrev p10_16_20 := refine p10_16 (4,false) (some ⟨true,true,2⟩)
def t10_16_20 : PartialAudit := .closed (.cycle 15 15 true (1))
theorem c10_16_20 : canonicalCheck 89 p10_16_20 5 t10_16_20 = true := by decide +kernel
theorem nr10_16_20 : canonicalResiduals p10_16_20 5 t10_16_20 = [] := by decide +kernel
abbrev p10_16_21 := refine p10_16 (4,false) (some ⟨true,true,3⟩)
def t10_16_21 : PartialAudit := .closed (.cycle 5 15 false (1))
theorem c10_16_21 : canonicalCheck 89 p10_16_21 5 t10_16_21 = true := by decide +kernel
theorem nr10_16_21 : canonicalResiduals p10_16_21 5 t10_16_21 = [] := by decide +kernel
abbrev p10_16_22 := refine p10_16 (4,false) (some ⟨true,true,4⟩)
def t10_16_22 : PartialAudit := .closed (.cycle 16 3 false (0))
theorem c10_16_22 : canonicalCheck 89 p10_16_22 5 t10_16_22 = true := by decide +kernel
theorem nr10_16_22 : canonicalResiduals p10_16_22 5 t10_16_22 = [] := by decide +kernel
abbrev p10_16_23 := refine p10_16 (4,false) (some ⟨true,true,5⟩)
def t10_16_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 11 52 false (3),
.cycle 24 22 true (2),
.last 24 (5,false),
.cycle 5 11 false (1),
.cycle 17 3 false (-1),
.last 18 (5,false),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.cycle 8 16 true (-1),
.cycle 24 22 true (0),
.last 23 (5,false),
.last 18 (5,false),
.cycle 6 15 false (1),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (1),
.cycle 17 3 false (-1),
.last 18 (5,false),
.cycle 11 26 true (0),
.cycle 22 18 true (2),
.last 35 (5,false),
.cycle 11 6 true (0),
.cycle 17 5 false (1),
.last 18 (5,false)]))
theorem c10_16_23 : canonicalCheck 89 p10_16_23 6 t10_16_23 = true := by decide +kernel
theorem nr10_16_23 : canonicalResiduals p10_16_23 6 t10_16_23 = [] := by decide +kernel
def k10_16 : Move → PartialAudit := byPartialMove [t10_16_00,t10_16_01,t10_16_02,t10_16_03,t10_16_04,t10_16_05,t10_16_06,t10_16_07,t10_16_08,t10_16_09,t10_16_10,t10_16_11,t10_16_12,t10_16_13,t10_16_14,t10_16_15,t10_16_16,t10_16_17,t10_16_18,t10_16_19,t10_16_20,t10_16_21,t10_16_22,t10_16_23]
def t10_16 : PartialAudit := .split 14 (4,false) k10_16
theorem q10_16 : zipQueryOK 89 p10_16 14 (4,false) = true := by decide
theorem ck10_16 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_16 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_16 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_16_00
  · exact c10_16_06
  · exact c10_16_12
  · exact c10_16_18
  · exact c10_16_01
  · exact c10_16_07
  · exact c10_16_13
  · exact c10_16_19
  · exact c10_16_02
  · exact c10_16_08
  · exact c10_16_14
  · exact c10_16_20
  · exact c10_16_03
  · exact c10_16_09
  · exact c10_16_15
  · exact c10_16_21
  · exact c10_16_04
  · exact c10_16_10
  · exact c10_16_16
  · exact c10_16_22
  · exact c10_16_05
  · exact c10_16_11
  · exact c10_16_17
  · exact c10_16_23
theorem c10_16 : canonicalCheck 89 p10_16 5 t10_16 = true := by
  simp only [t10_16,canonicalCheck,q10_16,Bool.true_and]
  exact allMoves_of _ ck10_16
theorem nr10_16 : canonicalResiduals p10_16 5 t10_16 = [] := by
  unfold t10_16
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_16_00
  · exact nr10_16_06
  · exact nr10_16_12
  · exact nr10_16_18
  · exact nr10_16_01
  · exact nr10_16_07
  · exact nr10_16_13
  · exact nr10_16_19
  · exact nr10_16_02
  · exact nr10_16_08
  · exact nr10_16_14
  · exact nr10_16_20
  · exact nr10_16_03
  · exact nr10_16_09
  · exact nr10_16_15
  · exact nr10_16_21
  · exact nr10_16_04
  · exact nr10_16_10
  · exact nr10_16_16
  · exact nr10_16_22
  · exact nr10_16_05
  · exact nr10_16_11
  · exact nr10_16_17
  · exact nr10_16_23
abbrev p10_17 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,false,5⟩)
abbrev p10_17_00 := refine p10_17 (5,false) (some ⟨false,false,0⟩)
def t10_17_00 : PartialAudit := .closed (.far false 5 ⟨0,[0, 1, 2, 3, 4, 4, 0, 1, 4, 4],[128, 256, 8, 262144, 1073741824, 1048576, 524288, 1048576, 32768, 1074003984, 1073741824, 128, 33554432, 67108864, 134217728, 1074003984, 1073741824, 256, 128, 256, 8, 262144, 1073741824, 1073741824, 33554432, 67108864, 134217728, 1359282256, 1073741824, 1174929536, 1073741824],[262144, 64, 16, 262144, 1073741840, 1073741824, 1073741840, 262144, 65536, 262144, 1073741824, 1073741824, 64, 16777216, 268435456, 64, 262144, 1073741824, 262144, 64, 16, 1073741840, 1073741824, 1073741824, 1359282256, 16777216, 268435456, 1359282256, 1359282240, 1073741824, 1073741824],2144073554⟩)
theorem c10_17_00 : canonicalCheck 89 p10_17_00 6 t10_17_00 = true := by decide +kernel
theorem nr10_17_00 : canonicalResiduals p10_17_00 6 t10_17_00 = [] := by decide +kernel
abbrev p10_17_01 := refine p10_17 (5,false) (some ⟨false,false,1⟩)
def t10_17_01 : PartialAudit := .closed (.cycle 9 34 true (-1))
theorem c10_17_01 : canonicalCheck 89 p10_17_01 6 t10_17_01 = true := by decide +kernel
theorem nr10_17_01 : canonicalResiduals p10_17_01 6 t10_17_01 = [] := by decide +kernel
abbrev p10_17_02 := refine p10_17 (5,false) (some ⟨false,false,2⟩)
def t10_17_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.cycle 12 37 true (-1),
.cycle 7 50 true (-1),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.cycle 19 1 false (-1),
.cycle 6 50 true (-1),
.cycle 23 1 false (1),
.cycle 21 1 false (1),
.cycle 8 42 true (-1),
.cycle 20 1 false (0),
.last 17 (5,true),
.cycle 9 8 true (-1),
.cycle 12 6 true (-1),
.cycle 7 10 true (-1),
.cycle 17 1 false (-1),
.cycle 16 1 false (0),
.cycle 19 1 false (-1),
.cycle 22 1 false (0),
.cycle 10 34 true (-1),
.cycle 17 19 true (0),
.cycle 5 12 true (-1),
.last 18 (5,true),
.last 17 (5,true)]))
theorem c10_17_02 : canonicalCheck 89 p10_17_02 6 t10_17_02 = true := by decide +kernel
theorem nr10_17_02 : canonicalResiduals p10_17_02 6 t10_17_02 = [] := by decide +kernel
abbrev p10_17_03 := refine p10_17 (5,false) (some ⟨false,false,3⟩)
def t10_17_03 : PartialAudit := .closed (.cycle 29 1 false (-3))
theorem c10_17_03 : canonicalCheck 89 p10_17_03 6 t10_17_03 = true := by decide +kernel
theorem nr10_17_03 : canonicalResiduals p10_17_03 6 t10_17_03 = [] := by decide +kernel
abbrev p10_17_04 := refine p10_17 (5,false) (some ⟨false,false,4⟩)
def t10_17_04 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.last 31 (5,true),
.cycle 8 14 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.last 27 (5,true),
.cycle 12 38 true (-3),
.last 29 (5,true),
.cycle 18 1 false (-2),
.cycle 15 4 true (-3),
.cycle 16 2 true (-3),
.last 29 (5,true),
.last 26 (5,true),
.last 31 (5,true),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.last 27 (5,true),
.last 29 (5,true),
.last 29 (5,true),
.cycle 8 11 false (1),
.last 20 (5,true),
.cycle 14 4 false (0)]))
theorem c10_17_04 : canonicalCheck 89 p10_17_04 6 t10_17_04 = true := by decide +kernel
theorem nr10_17_04 : canonicalResiduals p10_17_04 6 t10_17_04 = [] := by decide +kernel
abbrev p10_17_05 := refine p10_17 (5,false) (some ⟨false,false,5⟩)
def t10_17_05 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 30 1 false (-2),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 9 34 true (-1),
.last 28 (4,false),
.cycle 7 42 true (-1),
.cycle 16 1 false (0),
.last 16 (4,false),
.cycle 16 1 false (0),
.cycle 28 1 false (-2),
.last 18 (4,false),
.far false 5 ⟨0,[0, 1, 2, 0, 3, 4, 3, 4, 4, 4],[128, 256, 8, 1, 1073741824, 0, 2, 4, 32768, 1, 1073741824, 128, 33554432, 67108864, 2097152, 1, 1073741824, 4, 33554432, 67108864, 2097152, 1, 1073741824, 141, 33554432, 67108864, 134217728, 1359020113, 1073741824, 1593934303, 1073741824],[1, 64, 16, 1, 0, 1, 0, 1, 65536, 1, 1, 0, 64, 16777216, 4194304, 64, 1, 64, 16777216, 16777216, 4194304, 16777216, 17, 16777216, 1359020113, 16777216, 268435456, 1359020113, 1359020113, 1359020113, 1073741824],2135766032⟩,
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 9 34 true (-1),
.last 28 (4,false),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 14 2 true (-1)]))
theorem c10_17_05 : canonicalCheck 89 p10_17_05 6 t10_17_05 = true := by decide +kernel
theorem nr10_17_05 : canonicalResiduals p10_17_05 6 t10_17_05 = [] := by decide +kernel
abbrev p10_17_06 := refine p10_17 (5,false) (some ⟨false,true,0⟩)
def t10_17_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c10_17_06 : canonicalCheck 89 p10_17_06 6 t10_17_06 = true := by decide +kernel
theorem nr10_17_06 : canonicalResiduals p10_17_06 6 t10_17_06 = [] := by decide +kernel
abbrev p10_17_07 := refine p10_17 (5,false) (some ⟨false,true,1⟩)
def t10_17_07 : PartialAudit := .closed (.cycle 10 26 true (0))
theorem c10_17_07 : canonicalCheck 89 p10_17_07 6 t10_17_07 = true := by decide +kernel
theorem nr10_17_07 : canonicalResiduals p10_17_07 6 t10_17_07 = [] := by decide +kernel
abbrev p10_17_08 := refine p10_17 (5,false) (some ⟨false,true,2⟩)
def t10_17_08 : PartialAudit := .closed (.split 22 (4,false) (byMove [
.cycle 0 23 true (-1),
.cycle 15 16 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 16, 4, 128, 256, 8, 16, 16, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 4096, 4096, 4096],4096⟩,
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 0, 4, 128, 256, 8, 16, 128, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 4096, 4096, 4096],4096⟩,
.cycle 30 1 false (0),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 8, 4, 128, 256, 8, 16, 4096, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 4096, 4096, 4096],5120⟩,
.cycle 0 23 true (-1),
.cycle 15 16 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 4, 4, 128, 256, 8, 16, 4, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 4096, 4096, 4096],4096⟩,
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 8, 4, 128, 256, 8, 16, 8, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 4096, 4096, 4096],4096⟩,
.cycle 22 1 true (4),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 32, 4, 128, 256, 8, 16, 32, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 4096, 4096, 4096],4096⟩,
.cycle 12 23 true (0),
.cycle 21 3 true (3),
.cycle 12 25 true (0),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 16, 4, 128, 256, 8, 16, 16, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 4096, 4096, 4096],4096⟩,
.cycle 45 1 false (5),
.cycle 20 3 true (2),
.cycle 12 21 true (0),
.cycle 1 22 true (-1),
.cycle 15 15 true (1),
.cycle 18 10 true (2),
.cycle 22 1 true (4),
.cycle 8 20 true (-1)]))
theorem c10_17_08 : canonicalCheck 89 p10_17_08 6 t10_17_08 = true := by decide +kernel
theorem nr10_17_08 : canonicalResiduals p10_17_08 6 t10_17_08 = [] := by decide +kernel
abbrev p10_17_09 := refine p10_17 (5,false) (some ⟨false,true,3⟩)
def t10_17_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c10_17_09 : canonicalCheck 89 p10_17_09 6 t10_17_09 = true := by decide +kernel
theorem nr10_17_09 : canonicalResiduals p10_17_09 6 t10_17_09 = [] := by decide +kernel
abbrev p10_17_10 := refine p10_17 (5,false) (some ⟨false,true,4⟩)
def t10_17_10 : PartialAudit := .closed (.cycle 13 2 true (0))
theorem c10_17_10 : canonicalCheck 89 p10_17_10 6 t10_17_10 = true := by decide +kernel
theorem nr10_17_10 : canonicalResiduals p10_17_10 6 t10_17_10 = [] := by decide +kernel
abbrev p10_17_11 := refine p10_17 (5,false) (some ⟨false,true,5⟩)
def t10_17_11 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.last 42 (4,false),
.cycle 26 26 true (0),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 22 1 true (2),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.last 44 (4,false),
.cycle 8 19 true (-1),
.last 22 (4,false),
.cycle 18 1 true (4),
.cycle 9 34 true (-1),
.last 28 (4,false),
.cycle 7 42 true (-1),
.cycle 8 9 false (1),
.last 16 (4,false),
.cycle 14 2 true (0),
.cycle 11 26 true (0),
.cycle 1 21 true (-1),
.last 32 (4,false),
.cycle 30 9 true (1),
.cycle 15 2 true (1),
.cycle 18 1 true (4)]))
theorem c10_17_11 : canonicalCheck 89 p10_17_11 6 t10_17_11 = true := by decide +kernel
theorem nr10_17_11 : canonicalResiduals p10_17_11 6 t10_17_11 = [] := by decide +kernel
abbrev p10_17_12 := refine p10_17 (5,false) (some ⟨true,false,0⟩)
def t10_17_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c10_17_12 : canonicalCheck 89 p10_17_12 6 t10_17_12 = true := by decide +kernel
theorem nr10_17_12 : canonicalResiduals p10_17_12 6 t10_17_12 = [] := by decide +kernel
abbrev p10_17_13 := refine p10_17 (5,false) (some ⟨true,false,1⟩)
def t10_17_13 : PartialAudit := .closed (.cycle 12 9 false (1))
theorem c10_17_13 : canonicalCheck 89 p10_17_13 6 t10_17_13 = true := by decide +kernel
theorem nr10_17_13 : canonicalResiduals p10_17_13 6 t10_17_13 = [] := by decide +kernel
abbrev p10_17_14 := refine p10_17 (5,false) (some ⟨true,false,2⟩)
def t10_17_14 : PartialAudit := .closed (.cycle 7 11 false (1))
theorem c10_17_14 : canonicalCheck 89 p10_17_14 6 t10_17_14 = true := by decide +kernel
theorem nr10_17_14 : canonicalResiduals p10_17_14 6 t10_17_14 = [] := by decide +kernel
abbrev p10_17_15 := refine p10_17 (5,false) (some ⟨true,false,3⟩)
def t10_17_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c10_17_15 : canonicalCheck 89 p10_17_15 6 t10_17_15 = true := by decide +kernel
theorem nr10_17_15 : canonicalResiduals p10_17_15 6 t10_17_15 = [] := by decide +kernel
abbrev p10_17_16 := refine p10_17 (5,false) (some ⟨true,false,4⟩)
def t10_17_16 : PartialAudit := .closed (.split 17 (4,false) (byMove [
.last 24 (5,true),
.last 28 (5,true),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.cycle 6 12 false (1),
.cycle 15 6 true (-3),
.cycle 15 4 true (-3),
.cycle 8 10 false (1),
.cycle 15 3 false (-1),
.last 18 (5,true),
.cycle 9 9 false (1),
.cycle 12 7 false (1),
.cycle 7 11 false (1),
.cycle 18 1 false (-4),
.cycle 17 1 false (-3),
.cycle 16 2 false (-2),
.cycle 15 5 false (-1),
.cycle 10 8 false (1),
.cycle 12 6 false (1),
.cycle 5 13 false (1),
.last 19 (5,true),
.last 18 (5,true)]))
theorem c10_17_16 : canonicalCheck 89 p10_17_16 6 t10_17_16 = true := by decide +kernel
theorem nr10_17_16 : canonicalResiduals p10_17_16 6 t10_17_16 = [] := by decide +kernel
abbrev p10_17_17 := refine p10_17 (5,false) (some ⟨true,false,5⟩)
def t10_17_17 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 37 1 false (-3),
.cycle 19 8 true (-2),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 6 10 true (-1),
.cycle 20 1 false (0),
.cycle 18 1 false (0),
.cycle 8 8 true (-1),
.cycle 17 1 false (-1),
.cycle 20 1 false (4),
.cycle 9 7 false (1),
.cycle 12 5 false (1),
.cycle 7 9 false (1),
.cycle 16 1 false (-2),
.last 16 (4,false),
.cycle 16 1 false (-2),
.cycle 19 1 false (-1),
.cycle 10 6 true (-1),
.cycle 12 4 true (-1),
.cycle 5 11 false (1),
.cycle 15 2 true (-1),
.cycle 18 3 true (2)]))
theorem c10_17_17 : canonicalCheck 89 p10_17_17 6 t10_17_17 = true := by decide +kernel
theorem nr10_17_17 : canonicalResiduals p10_17_17 6 t10_17_17 = [] := by decide +kernel
abbrev p10_17_18 := refine p10_17 (5,false) (some ⟨true,true,0⟩)
def t10_17_18 : PartialAudit := .closed (.cycle 11 4 true (0))
theorem c10_17_18 : canonicalCheck 89 p10_17_18 6 t10_17_18 = true := by decide +kernel
theorem nr10_17_18 : canonicalResiduals p10_17_18 6 t10_17_18 = [] := by decide +kernel
abbrev p10_17_19 := refine p10_17 (5,false) (some ⟨true,true,1⟩)
def t10_17_19 : PartialAudit := .closed (.cycle 10 26 true (0))
theorem c10_17_19 : canonicalCheck 89 p10_17_19 6 t10_17_19 = true := by decide +kernel
theorem nr10_17_19 : canonicalResiduals p10_17_19 6 t10_17_19 = [] := by decide +kernel
abbrev p10_17_20 := refine p10_17 (5,false) (some ⟨true,true,2⟩)
def t10_17_20 : PartialAudit := .closed (.split 22 (4,false) (byMove [
.cycle 12 21 true (0),
.cycle 12 20 true (0),
.cycle 12 19 true (0),
.cycle 11 14 true (0),
.last 25 (5,true),
.cycle 12 20 true (0),
.cycle 0 23 true (-1),
.cycle 15 16 true (1),
.cycle 12 27 true (0),
.cycle 12 22 true (0),
.cycle 22 1 true (4),
.cycle 15 16 true (1),
.cycle 12 23 true (0),
.cycle 21 3 true (3),
.cycle 12 25 true (0),
.cycle 12 17 true (0),
.last 25 (5,true),
.cycle 20 3 true (2),
.cycle 12 21 true (0),
.cycle 1 22 true (-1),
.cycle 15 15 true (1),
.cycle 18 10 true (2),
.cycle 22 1 true (4),
.cycle 2 22 true (-1)]))
theorem c10_17_20 : canonicalCheck 89 p10_17_20 6 t10_17_20 = true := by decide +kernel
theorem nr10_17_20 : canonicalResiduals p10_17_20 6 t10_17_20 = [] := by decide +kernel
abbrev p10_17_21 := refine p10_17 (5,false) (some ⟨true,true,3⟩)
def t10_17_21 : PartialAudit := .closed (.cycle 5 15 false (1))
theorem c10_17_21 : canonicalCheck 89 p10_17_21 6 t10_17_21 = true := by decide +kernel
theorem nr10_17_21 : canonicalResiduals p10_17_21 6 t10_17_21 = [] := by decide +kernel
abbrev p10_17_22 := refine p10_17 (5,false) (some ⟨true,true,4⟩)
def t10_17_22 : PartialAudit := .closed (.split 16 (5,true) (byMove [
.far false 5 ⟨0,[0, 1, 2, 3, 4, 4, 0, 1, 4, 4],[128, 256, 8, 262144, 1073741824, 1024, 524288, 1048576, 32768, 1074003984, 1073741824, 4194304, 33554432, 67108864, 134217728, 1074003984, 1073741824, 268435456, 128, 256, 8, 262144, 1073741824, 1024, 33554432, 67108864, 134217728, 1359282256, 1073741824, 268435456, 1073741824],[262144, 64, 16, 262144, 1073741840, 1048576, 1073741840, 262144, 65536, 262144, 1073741840, 128, 64, 16777216, 268435456, 64, 262144, 256, 262144, 64, 16, 1073741840, 262144, 1073741824, 1359282256, 16777216, 268435456, 1359282256, 1359282240, 1174929536, 1073741824],2144075634⟩,
.cycle 9 42 true (-1),
.last 18 (4,false),
.cycle 35 1 false (-3),
.last 21 (4,false),
.last 19 (4,false),
.cycle 6 50 true (-1),
.cycle 10 34 true (0),
.last 28 (4,false),
.cycle 8 42 true (-1),
.cycle 13 4 true (0),
.last 21 (4,false),
.cycle 6 11 false (1),
.cycle 12 13 false (1),
.cycle 7 15 false (1),
.cycle 8 9 false (1),
.last 21 (4,false),
.cycle 17 3 false (-1),
.cycle 11 6 true (0),
.cycle 10 34 true (0),
.last 28 (4,false),
.cycle 5 19 false (1),
.cycle 15 2 true (0),
.last 21 (4,false)]))
theorem c10_17_22 : canonicalCheck 89 p10_17_22 6 t10_17_22 = true := by decide +kernel
theorem nr10_17_22 : canonicalResiduals p10_17_22 6 t10_17_22 = [] := by decide +kernel
abbrev p10_17_23 := refine p10_17 (5,false) (some ⟨true,true,5⟩)
def t10_17_23 : PartialAudit := .closed (.split 15 (5,true) (byMove [
.cycle 11 52 false (3),
.cycle 24 22 true (2),
.last 17 (4,false),
.cycle 5 11 false (1),
.last 18 (4,false),
.cycle 40 1 true (-4),
.cycle 0 26 true (-1),
.cycle 28 18 true (4),
.cycle 8 16 true (-1),
.cycle 24 22 true (0),
.last 22 (4,false),
.cycle 18 1 true (4),
.cycle 6 15 false (1),
.cycle 10 6 true (0),
.cycle 12 4 true (0),
.cycle 5 11 false (1),
.last 18 (4,false),
.cycle 16 3 false (0),
.cycle 11 26 true (0),
.cycle 22 18 true (2),
.last 34 (4,false),
.cycle 11 6 true (0),
.cycle 15 2 true (1),
.cycle 18 1 true (4)]))
theorem c10_17_23 : canonicalCheck 89 p10_17_23 6 t10_17_23 = true := by decide +kernel
theorem nr10_17_23 : canonicalResiduals p10_17_23 6 t10_17_23 = [] := by decide +kernel
def k10_17 : Move → PartialAudit := byPartialMove [t10_17_00,t10_17_01,t10_17_02,t10_17_03,t10_17_04,t10_17_05,t10_17_06,t10_17_07,t10_17_08,t10_17_09,t10_17_10,t10_17_11,t10_17_12,t10_17_13,t10_17_14,t10_17_15,t10_17_16,t10_17_17,t10_17_18,t10_17_19,t10_17_20,t10_17_21,t10_17_22,t10_17_23]
def t10_17 : PartialAudit := .split 14 (5,false) k10_17
theorem q10_17 : zipQueryOK 89 p10_17 14 (5,false) = true := by decide
theorem ck10_17 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p10_17 (5,false) (some m)) (max 6 (m.next.val+1)) (k10_17 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_17_00
  · exact c10_17_06
  · exact c10_17_12
  · exact c10_17_18
  · exact c10_17_01
  · exact c10_17_07
  · exact c10_17_13
  · exact c10_17_19
  · exact c10_17_02
  · exact c10_17_08
  · exact c10_17_14
  · exact c10_17_20
  · exact c10_17_03
  · exact c10_17_09
  · exact c10_17_15
  · exact c10_17_21
  · exact c10_17_04
  · exact c10_17_10
  · exact c10_17_16
  · exact c10_17_22
  · exact c10_17_05
  · exact c10_17_11
  · exact c10_17_17
  · exact c10_17_23
theorem c10_17 : canonicalCheck 89 p10_17 6 t10_17 = true := by
  simp only [t10_17,canonicalCheck,q10_17,Bool.true_and]
  exact allMoves_of _ ck10_17
theorem nr10_17 : canonicalResiduals p10_17 6 t10_17 = [] := by
  unfold t10_17
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_17_00
  · exact nr10_17_06
  · exact nr10_17_12
  · exact nr10_17_18
  · exact nr10_17_01
  · exact nr10_17_07
  · exact nr10_17_13
  · exact nr10_17_19
  · exact nr10_17_02
  · exact nr10_17_08
  · exact nr10_17_14
  · exact nr10_17_20
  · exact nr10_17_03
  · exact nr10_17_09
  · exact nr10_17_15
  · exact nr10_17_21
  · exact nr10_17_04
  · exact nr10_17_10
  · exact nr10_17_16
  · exact nr10_17_22
  · exact nr10_17_05
  · exact nr10_17_11
  · exact nr10_17_17
  · exact nr10_17_23
abbrev p10_18 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,true,0⟩)
def t10_18 : PartialAudit := .closed (.cycle 11 18 true (0))
theorem c10_18 : canonicalCheck 89 p10_18 5 t10_18 = true := by decide +kernel
theorem nr10_18 : canonicalResiduals p10_18 5 t10_18 = [] := by decide +kernel
abbrev p10_19 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨true,true,1⟩)
def t10_19 : PartialAudit := .closed (.cycle 1 17 true (-1))
theorem c10_19 : canonicalCheck 89 p10_19 5 t10_19 = true := by decide +kernel
theorem nr10_19 : canonicalResiduals p10_19 5 t10_19 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
