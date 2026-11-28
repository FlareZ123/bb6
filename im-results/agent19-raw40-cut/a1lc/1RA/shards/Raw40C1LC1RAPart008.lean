import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p10_10 := refine (refine p (2,true) (some ⟨false,true,4⟩)) (4,true) (some ⟨false,true,4⟩)
abbrev p10_10_00 := refine p10_10 (4,false) (some ⟨false,false,0⟩)
def t10_10_00 : PartialAudit := .closed (.cycle 0 17 true (-1))
theorem c10_10_00 : canonicalCheck 89 p10_10_00 5 t10_10_00 = true := by decide +kernel
theorem nr10_10_00 : canonicalResiduals p10_10_00 5 t10_10_00 = [] := by decide +kernel
abbrev p10_10_01 := refine p10_10 (4,false) (some ⟨false,false,1⟩)
def t10_10_01 : PartialAudit := .closed (.cycle 14 12 true (2))
theorem c10_10_01 : canonicalCheck 89 p10_10_01 5 t10_10_01 = true := by decide +kernel
theorem nr10_10_01 : canonicalResiduals p10_10_01 5 t10_10_01 = [] := by decide +kernel
abbrev p10_10_02 := refine p10_10 (4,false) (some ⟨false,false,2⟩)
def t10_10_02 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 17, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c10_10_02 : canonicalCheck 89 p10_10_02 5 t10_10_02 = true := by decide +kernel
theorem nr10_10_02 : canonicalResiduals p10_10_02 5 t10_10_02 = [] := by decide +kernel
abbrev p10_10_03 := refine p10_10 (4,false) (some ⟨false,false,3⟩)
def t10_10_03 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 2, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c10_10_03 : canonicalCheck 89 p10_10_03 5 t10_10_03 = true := by decide +kernel
theorem nr10_10_03 : canonicalResiduals p10_10_03 5 t10_10_03 = [] := by decide +kernel
abbrev p10_10_04 := refine p10_10 (4,false) (some ⟨false,false,4⟩)
def t10_10_04 : PartialAudit := .closed (.cycle 22 1 false (0))
theorem c10_10_04 : canonicalCheck 89 p10_10_04 5 t10_10_04 = true := by decide +kernel
theorem nr10_10_04 : canonicalResiduals p10_10_04 5 t10_10_04 = [] := by decide +kernel
abbrev p10_10_05 := refine p10_10 (4,false) (some ⟨false,false,5⟩)
def t10_10_05 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 0 18 true (-1),
.cycle 14 13 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 0, 16, 128, 256, 8, 16, 4096, 0, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 16, 4096, 4096],5120⟩,
.cycle 8 13 false (4),
.last 21 (5,true),
.last 21 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 8, 4, 128, 256, 8, 16, 4096, 4, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 16, 4096, 4096],5120⟩,
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 16, 8, 128, 256, 8, 16, 4096, 8, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 16, 4096, 4096],5120⟩,
.cycle 16 2 true (3),
.cycle 17 1 true (3),
.cycle 13 16 true (1),
.cycle 15 10 true (2),
.cycle 13 18 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 0, 16, 128, 256, 8, 16, 4096, 16, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 16, 4096, 4096],5120⟩,
.last 21 (5,true),
.last 21 (5,true),
.cycle 13 14 true (1),
.cycle 1 17 true (-1),
.cycle 14 12 true (2),
.cycle 15 9 true (2),
.last 19 (5,true),
.cycle 17 1 true (3)]))
theorem c10_10_05 : canonicalCheck 89 p10_10_05 6 t10_10_05 = true := by decide +kernel
theorem nr10_10_05 : canonicalResiduals p10_10_05 6 t10_10_05 = [] := by decide +kernel
abbrev p10_10_06 := refine p10_10 (4,false) (some ⟨false,true,0⟩)
def t10_10_06 : PartialAudit := .closed (.cycle 0 17 true (-1))
theorem c10_10_06 : canonicalCheck 89 p10_10_06 5 t10_10_06 = true := by decide +kernel
theorem nr10_10_06 : canonicalResiduals p10_10_06 5 t10_10_06 = [] := by decide +kernel
abbrev p10_10_07 := refine p10_10 (4,false) (some ⟨false,true,1⟩)
def t10_10_07 : PartialAudit := .closed (.cycle 14 12 true (2))
theorem c10_10_07 : canonicalCheck 89 p10_10_07 5 t10_10_07 = true := by decide +kernel
theorem nr10_10_07 : canonicalResiduals p10_10_07 5 t10_10_07 = [] := by decide +kernel
abbrev p10_10_08 := refine p10_10 (4,false) (some ⟨false,true,2⟩)
def t10_10_08 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 4, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c10_10_08 : canonicalCheck 89 p10_10_08 5 t10_10_08 = true := by decide +kernel
theorem nr10_10_08 : canonicalResiduals p10_10_08 5 t10_10_08 = [] := by decide +kernel
abbrev p10_10_09 := refine p10_10 (4,false) (some ⟨false,true,3⟩)
def t10_10_09 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 8, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c10_10_09 : canonicalCheck 89 p10_10_09 5 t10_10_09 = true := by decide +kernel
theorem nr10_10_09 : canonicalResiduals p10_10_09 5 t10_10_09 = [] := by decide +kernel
abbrev p10_10_10 := refine p10_10 (4,false) (some ⟨false,true,4⟩)
def t10_10_10 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c10_10_10 : canonicalCheck 89 p10_10_10 5 t10_10_10 = true := by decide +kernel
theorem nr10_10_10 : canonicalResiduals p10_10_10 5 t10_10_10 = [] := by decide +kernel
abbrev p10_10_11 := refine p10_10 (4,false) (some ⟨false,true,5⟩)
def t10_10_11 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 49, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 34, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.cycle 16 2 true (4),
.last 23 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 4, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 8, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.cycle 16 2 true (4),
.cycle 17 1 true (5),
.cycle 13 16 true (1),
.cycle 16 4 true (4),
.cycle 13 18 true (1),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 32, 17, 64],[17, 1, 16, 17, 16, 64, 64],64⟩,
.last 19 (5,true),
.last 23 (5,true),
.cycle 13 14 true (1),
.cycle 1 17 true (-1),
.cycle 14 12 true (2),
.cycle 15 9 true (3),
.cycle 16 2 true (4),
.cycle 17 1 true (5)]))
theorem c10_10_11 : canonicalCheck 89 p10_10_11 6 t10_10_11 = true := by decide +kernel
theorem nr10_10_11 : canonicalResiduals p10_10_11 6 t10_10_11 = [] := by decide +kernel
abbrev p10_10_12 := refine p10_10 (4,false) (some ⟨true,false,0⟩)
def t10_10_12 : PartialAudit := .closed (.cycle 13 15 true (1))
theorem c10_10_12 : canonicalCheck 89 p10_10_12 5 t10_10_12 = true := by decide +kernel
theorem nr10_10_12 : canonicalResiduals p10_10_12 5 t10_10_12 = [] := by decide +kernel
abbrev p10_10_13 := refine p10_10 (4,false) (some ⟨true,false,1⟩)
def t10_10_13 : PartialAudit := .closed (.cycle 16 3 true (3))
theorem c10_10_13 : canonicalCheck 89 p10_10_13 5 t10_10_13 = true := by decide +kernel
theorem nr10_10_13 : canonicalResiduals p10_10_13 5 t10_10_13 = [] := by decide +kernel
abbrev p10_10_14 := refine p10_10 (4,false) (some ⟨true,false,2⟩)
def t10_10_14 : PartialAudit := .closed (.cycle 13 17 true (1))
theorem c10_10_14 : canonicalCheck 89 p10_10_14 5 t10_10_14 = true := by decide +kernel
theorem nr10_10_14 : canonicalResiduals p10_10_14 5 t10_10_14 = [] := by decide +kernel
abbrev p10_10_15 := refine p10_10 (4,false) (some ⟨true,false,3⟩)
def t10_10_15 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 17, 17, 64, 64],[17, 1, 16, 17, 16, 64, 64],96⟩)
theorem c10_10_15 : canonicalCheck 89 p10_10_15 5 t10_10_15 = true := by decide +kernel
theorem nr10_10_15 : canonicalResiduals p10_10_15 5 t10_10_15 = [] := by decide +kernel
abbrev p10_10_16 := refine p10_10 (4,false) (some ⟨true,false,4⟩)
def t10_10_16 : PartialAudit := .closed (.cycle 27 1 false (5))
theorem c10_10_16 : canonicalCheck 89 p10_10_16 5 t10_10_16 = true := by decide +kernel
theorem nr10_10_16 : canonicalResiduals p10_10_16 5 t10_10_16 = [] := by decide +kernel
abbrev p10_10_17 := refine p10_10 (4,false) (some ⟨true,false,5⟩)
def t10_10_17 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 15 16 true (2),
.cycle 13 19 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 16, 16, 128, 256, 8, 16, 4096, 16, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 16, 4096, 4096],5120⟩,
.cycle 8 13 false (4),
.last 21 (5,true),
.last 21 (5,true),
.cycle 13 19 true (1),
.cycle 13 15 true (1),
.cycle 16 3 true (3),
.cycle 13 17 true (1),
.cycle 15 3 true (3),
.last 18 (5,true),
.cycle 15 7 true (2),
.cycle 15 5 true (2),
.cycle 15 9 true (2),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 16, 16, 16, 128, 256, 8, 16, 4096, 16, 4096],[64, 64, 16, 64, 16, 4096, 16, 64, 16, 16, 16, 4096, 4096],5120⟩,
.last 21 (5,true),
.last 21 (5,true),
.cycle 15 5 true (3),
.cycle 13 15 true (1),
.cycle 16 3 true (3),
.cycle 15 11 true (2),
.cycle 15 3 true (3),
.last 18 (5,true)]))
theorem c10_10_17 : canonicalCheck 89 p10_10_17 6 t10_10_17 = true := by decide +kernel
theorem nr10_10_17 : canonicalResiduals p10_10_17 6 t10_10_17 = [] := by decide +kernel
abbrev p10_10_18 := refine p10_10 (4,false) (some ⟨true,true,0⟩)
def t10_10_18 : PartialAudit := .closed (.cycle 13 13 true (1))
theorem c10_10_18 : canonicalCheck 89 p10_10_18 5 t10_10_18 = true := by decide +kernel
theorem nr10_10_18 : canonicalResiduals p10_10_18 5 t10_10_18 = [] := by decide +kernel
abbrev p10_10_19 := refine p10_10 (4,false) (some ⟨true,true,1⟩)
def t10_10_19 : PartialAudit := .closed (.cycle 1 16 true (-1))
theorem c10_10_19 : canonicalCheck 89 p10_10_19 5 t10_10_19 = true := by decide +kernel
theorem nr10_10_19 : canonicalResiduals p10_10_19 5 t10_10_19 = [] := by decide +kernel
abbrev p10_10_20 := refine p10_10 (4,false) (some ⟨true,true,2⟩)
def t10_10_20 : PartialAudit := .closed (.cycle 14 11 true (2))
theorem c10_10_20 : canonicalCheck 89 p10_10_20 5 t10_10_20 = true := by decide +kernel
theorem nr10_10_20 : canonicalResiduals p10_10_20 5 t10_10_20 = [] := by decide +kernel
abbrev p10_10_21 := refine p10_10 (4,false) (some ⟨true,true,3⟩)
def t10_10_21 : PartialAudit := .closed (.cycle 15 8 true (3))
theorem c10_10_21 : canonicalCheck 89 p10_10_21 5 t10_10_21 = true := by decide +kernel
theorem nr10_10_21 : canonicalResiduals p10_10_21 5 t10_10_21 = [] := by decide +kernel
abbrev p10_10_22 := refine p10_10 (4,false) (some ⟨true,true,4⟩)
def t10_10_22 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c10_10_22 : canonicalCheck 89 p10_10_22 5 t10_10_22 = true := by decide +kernel
theorem nr10_10_22 : canonicalResiduals p10_10_22 5 t10_10_22 = [] := by decide +kernel
abbrev p10_10_23 := refine p10_10 (4,false) (some ⟨true,true,5⟩)
def t10_10_23 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 13 19 true (1),
.cycle 13 15 true (1),
.cycle 16 3 true (4),
.cycle 13 17 true (1),
.cycle 15 3 true (3),
.last 18 (5,true),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.cycle 8 14 true (-1),
.cycle 14 11 true (2),
.cycle 16 2 true (4),
.cycle 17 1 true (5),
.cycle 15 10 true (3),
.cycle 15 6 true (3),
.cycle 15 4 true (3),
.cycle 15 8 true (3),
.cycle 14 4 true (2),
.last 18 (5,true),
.cycle 13 14 true (1),
.cycle 13 13 true (1),
.cycle 2 16 true (-1),
.cycle 14 13 true (2),
.cycle 16 2 true (4),
.cycle 17 1 true (5)]))
theorem c10_10_23 : canonicalCheck 89 p10_10_23 6 t10_10_23 = true := by decide +kernel
theorem nr10_10_23 : canonicalResiduals p10_10_23 6 t10_10_23 = [] := by decide +kernel
def k10_10 : Move → PartialAudit := byPartialMove [t10_10_00,t10_10_01,t10_10_02,t10_10_03,t10_10_04,t10_10_05,t10_10_06,t10_10_07,t10_10_08,t10_10_09,t10_10_10,t10_10_11,t10_10_12,t10_10_13,t10_10_14,t10_10_15,t10_10_16,t10_10_17,t10_10_18,t10_10_19,t10_10_20,t10_10_21,t10_10_22,t10_10_23]
def t10_10 : PartialAudit := .split 16 (4,false) k10_10
theorem q10_10 : zipQueryOK 89 p10_10 16 (4,false) = true := by decide
theorem ck10_10 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10_10 (4,false) (some m)) (max 5 (m.next.val+1)) (k10_10 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_10_00
  · exact c10_10_06
  · exact c10_10_12
  · exact c10_10_18
  · exact c10_10_01
  · exact c10_10_07
  · exact c10_10_13
  · exact c10_10_19
  · exact c10_10_02
  · exact c10_10_08
  · exact c10_10_14
  · exact c10_10_20
  · exact c10_10_03
  · exact c10_10_09
  · exact c10_10_15
  · exact c10_10_21
  · exact c10_10_04
  · exact c10_10_10
  · exact c10_10_16
  · exact c10_10_22
  · exact c10_10_05
  · exact c10_10_11
  · exact c10_10_17
  · exact c10_10_23
theorem c10_10 : canonicalCheck 89 p10_10 5 t10_10 = true := by
  simp only [t10_10,canonicalCheck,q10_10,Bool.true_and]
  exact allMoves_of _ ck10_10
theorem nr10_10 : canonicalResiduals p10_10 5 t10_10 = [] := by
  unfold t10_10
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_10_00
  · exact nr10_10_06
  · exact nr10_10_12
  · exact nr10_10_18
  · exact nr10_10_01
  · exact nr10_10_07
  · exact nr10_10_13
  · exact nr10_10_19
  · exact nr10_10_02
  · exact nr10_10_08
  · exact nr10_10_14
  · exact nr10_10_20
  · exact nr10_10_03
  · exact nr10_10_09
  · exact nr10_10_15
  · exact nr10_10_21
  · exact nr10_10_04
  · exact nr10_10_10
  · exact nr10_10_16
  · exact nr10_10_22
  · exact nr10_10_05
  · exact nr10_10_11
  · exact nr10_10_17
  · exact nr10_10_23
end BB6.Agent19Raw40.Raw40C1LC1RA
