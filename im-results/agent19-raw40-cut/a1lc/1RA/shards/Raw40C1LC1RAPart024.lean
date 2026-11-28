import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p22_22 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,true,4⟩)
abbrev p22_22_00 := refine p22_22 (4,false) (some ⟨false,false,0⟩)
def t22_22_00 : PartialAudit := .closed (.cycle 15 4 true (2))
theorem c22_22_00 : canonicalCheck 89 p22_22_00 5 t22_22_00 = true := by decide +kernel
theorem nr22_22_00 : canonicalResiduals p22_22_00 5 t22_22_00 = [] := by decide +kernel
abbrev p22_22_01 := refine p22_22 (4,false) (some ⟨false,false,1⟩)
def t22_22_01 : PartialAudit := .closed (.cycle 13 14 true (1))
theorem c22_22_01 : canonicalCheck 89 p22_22_01 5 t22_22_01 = true := by decide +kernel
theorem nr22_22_01 : canonicalResiduals p22_22_01 5 t22_22_01 = [] := by decide +kernel
abbrev p22_22_02 := refine p22_22 (4,false) (some ⟨false,false,2⟩)
def t22_22_02 : PartialAudit := .closed (.cycle 16 2 true (3))
theorem c22_22_02 : canonicalCheck 89 p22_22_02 5 t22_22_02 = true := by decide +kernel
theorem nr22_22_02 : canonicalResiduals p22_22_02 5 t22_22_02 = [] := by decide +kernel
abbrev p22_22_03 := refine p22_22 (4,false) (some ⟨false,false,3⟩)
def t22_22_03 : PartialAudit := .closed (.cycle 14 6 true (1))
theorem c22_22_03 : canonicalCheck 89 p22_22_03 5 t22_22_03 = true := by decide +kernel
theorem nr22_22_03 : canonicalResiduals p22_22_03 5 t22_22_03 = [] := by decide +kernel
abbrev p22_22_04 := refine p22_22 (4,false) (some ⟨false,false,4⟩)
def t22_22_04 : PartialAudit := .closed (.cycle 15 2 true (3))
theorem c22_22_04 : canonicalCheck 89 p22_22_04 5 t22_22_04 = true := by decide +kernel
theorem nr22_22_04 : canonicalResiduals p22_22_04 5 t22_22_04 = [] := by decide +kernel
abbrev p22_22_05 := refine p22_22 (4,false) (some ⟨false,false,5⟩)
def t22_22_05 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 15 39 false (4),
.cycle 13 15 true (1),
.cycle 31 1 false (-1),
.cycle 29 11 false (2),
.last 31 (5,false),
.last 22 (5,false),
.cycle 0 18 true (-1),
.cycle 14 13 true (2),
.cycle 13 14 true (0),
.cycle 13 11 true (0),
.last 19 (5,false),
.last 18 (5,false),
.cycle 14 6 true (1),
.cycle 15 6 true (2),
.cycle 15 4 true (2),
.cycle 11 8 true (0),
.cycle 14 4 true (2),
.last 22 (5,false),
.cycle 13 14 true (1),
.cycle 13 13 true (1),
.cycle 13 12 true (1),
.cycle 11 9 true (0),
.cycle 16 2 true (3),
.last 18 (5,false)]))
theorem c22_22_05 : canonicalCheck 89 p22_22_05 6 t22_22_05 = true := by decide +kernel
theorem nr22_22_05 : canonicalResiduals p22_22_05 6 t22_22_05 = [] := by decide +kernel
abbrev p22_22_06 := refine p22_22 (4,false) (some ⟨false,true,0⟩)
def t22_22_06 : PartialAudit := .closed (.cycle 0 17 true (-1))
theorem c22_22_06 : canonicalCheck 89 p22_22_06 5 t22_22_06 = true := by decide +kernel
theorem nr22_22_06 : canonicalResiduals p22_22_06 5 t22_22_06 = [] := by decide +kernel
abbrev p22_22_07 := refine p22_22 (4,false) (some ⟨false,true,1⟩)
def t22_22_07 : PartialAudit := .closed (.cycle 14 12 true (2))
theorem c22_22_07 : canonicalCheck 89 p22_22_07 5 t22_22_07 = true := by decide +kernel
theorem nr22_22_07 : canonicalResiduals p22_22_07 5 t22_22_07 = [] := by decide +kernel
abbrev p22_22_08 := refine p22_22 (4,false) (some ⟨false,true,2⟩)
def t22_22_08 : PartialAudit := .closed (.cycle 13 13 true (1))
theorem c22_22_08 : canonicalCheck 89 p22_22_08 5 t22_22_08 = true := by decide +kernel
theorem nr22_22_08 : canonicalResiduals p22_22_08 5 t22_22_08 = [] := by decide +kernel
abbrev p22_22_09 := refine p22_22 (4,false) (some ⟨false,true,3⟩)
def t22_22_09 : PartialAudit := .closed (.cycle 13 10 true (1))
theorem c22_22_09 : canonicalCheck 89 p22_22_09 5 t22_22_09 = true := by decide +kernel
theorem nr22_22_09 : canonicalResiduals p22_22_09 5 t22_22_09 = [] := by decide +kernel
abbrev p22_22_10 := refine p22_22 (4,false) (some ⟨false,true,4⟩)
def t22_22_10 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c22_22_10 : canonicalCheck 89 p22_22_10 5 t22_22_10 = true := by decide +kernel
theorem nr22_22_10 : canonicalResiduals p22_22_10 5 t22_22_10 = [] := by decide +kernel
abbrev p22_22_11 := refine p22_22 (4,false) (some ⟨false,true,5⟩)
def t22_22_11 : PartialAudit := .closed (.split 17 (5,false) (byMove [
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
theorem c22_22_11 : canonicalCheck 89 p22_22_11 6 t22_22_11 = true := by decide +kernel
theorem nr22_22_11 : canonicalResiduals p22_22_11 6 t22_22_11 = [] := by decide +kernel
abbrev p22_22_12 := refine p22_22 (4,false) (some ⟨true,false,0⟩)
def t22_22_12 : PartialAudit := .closed (.cycle 14 5 true (2))
theorem c22_22_12 : canonicalCheck 89 p22_22_12 5 t22_22_12 = true := by decide +kernel
theorem nr22_22_12 : canonicalResiduals p22_22_12 5 t22_22_12 = [] := by decide +kernel
abbrev p22_22_13 := refine p22_22 (4,false) (some ⟨true,false,1⟩)
def t22_22_13 : PartialAudit := .closed (.cycle 15 5 true (3))
theorem c22_22_13 : canonicalCheck 89 p22_22_13 5 t22_22_13 = true := by decide +kernel
theorem nr22_22_13 : canonicalResiduals p22_22_13 5 t22_22_13 = [] := by decide +kernel
abbrev p22_22_14 := refine p22_22 (4,false) (some ⟨true,false,2⟩)
def t22_22_14 : PartialAudit := .closed (.cycle 15 3 true (3))
theorem c22_22_14 : canonicalCheck 89 p22_22_14 5 t22_22_14 = true := by decide +kernel
theorem nr22_22_14 : canonicalResiduals p22_22_14 5 t22_22_14 = [] := by decide +kernel
abbrev p22_22_15 := refine p22_22 (4,false) (some ⟨true,false,3⟩)
def t22_22_15 : PartialAudit := .closed (.cycle 11 7 true (0))
theorem c22_22_15 : canonicalCheck 89 p22_22_15 5 t22_22_15 = true := by decide +kernel
theorem nr22_22_15 : canonicalResiduals p22_22_15 5 t22_22_15 = [] := by decide +kernel
abbrev p22_22_16 := refine p22_22 (4,false) (some ⟨true,false,4⟩)
def t22_22_16 : PartialAudit := .closed (.cycle 14 3 true (2))
theorem c22_22_16 : canonicalCheck 89 p22_22_16 5 t22_22_16 = true := by decide +kernel
theorem nr22_22_16 : canonicalResiduals p22_22_16 5 t22_22_16 = [] := by decide +kernel
abbrev p22_22_17 := refine p22_22 (4,false) (some ⟨true,false,5⟩)
def t22_22_17 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 1024, 4096, 4096, 128, 256, 8, 1024, 1088, 4096, 4096],[64, 64, 1024, 64, 1024, 256, 1024, 64, 1024, 1024, 1024, 1216, 4096],6192⟩,
.cycle 13 17 true (1),
.cycle 31 1 false (-1),
.cycle 29 11 false (2),
.last 31 (5,false),
.last 22 (5,false),
.cycle 13 19 true (1),
.cycle 13 15 true (1),
.cycle 16 3 true (3),
.cycle 13 17 true (1),
.cycle 15 3 true (3),
.last 19 (5,false),
.cycle 11 7 true (0),
.cycle 14 7 true (2),
.cycle 14 5 true (2),
.cycle 13 9 true (0),
.cycle 13 5 true (1),
.last 22 (5,false),
.cycle 15 5 true (3),
.cycle 13 15 true (1),
.cycle 16 3 true (3),
.cycle 14 7 true (2),
.cycle 15 3 true (3),
.last 19 (5,false)]))
theorem c22_22_17 : canonicalCheck 89 p22_22_17 6 t22_22_17 = true := by decide +kernel
theorem nr22_22_17 : canonicalResiduals p22_22_17 6 t22_22_17 = [] := by decide +kernel
abbrev p22_22_18 := refine p22_22 (4,false) (some ⟨true,true,0⟩)
def t22_22_18 : PartialAudit := .closed (.cycle 13 13 true (1))
theorem c22_22_18 : canonicalCheck 89 p22_22_18 5 t22_22_18 = true := by decide +kernel
theorem nr22_22_18 : canonicalResiduals p22_22_18 5 t22_22_18 = [] := by decide +kernel
abbrev p22_22_19 := refine p22_22 (4,false) (some ⟨true,true,1⟩)
def t22_22_19 : PartialAudit := .closed (.cycle 13 12 true (1))
theorem c22_22_19 : canonicalCheck 89 p22_22_19 5 t22_22_19 = true := by decide +kernel
theorem nr22_22_19 : canonicalResiduals p22_22_19 5 t22_22_19 = [] := by decide +kernel
abbrev p22_22_20 := refine p22_22 (4,false) (some ⟨true,true,2⟩)
def t22_22_20 : PartialAudit := .closed (.cycle 13 11 true (1))
theorem c22_22_20 : canonicalCheck 89 p22_22_20 5 t22_22_20 = true := by decide +kernel
theorem nr22_22_20 : canonicalResiduals p22_22_20 5 t22_22_20 = [] := by decide +kernel
abbrev p22_22_21 := refine p22_22 (4,false) (some ⟨true,true,3⟩)
def t22_22_21 : PartialAudit := .closed (.cycle 11 8 true (0))
theorem c22_22_21 : canonicalCheck 89 p22_22_21 5 t22_22_21 = true := by decide +kernel
theorem nr22_22_21 : canonicalResiduals p22_22_21 5 t22_22_21 = [] := by decide +kernel
abbrev p22_22_22 := refine p22_22 (4,false) (some ⟨true,true,4⟩)
def t22_22_22 : PartialAudit := .closed (.cycle 16 1 true (4))
theorem c22_22_22 : canonicalCheck 89 p22_22_22 5 t22_22_22 = true := by decide +kernel
theorem nr22_22_22 : canonicalResiduals p22_22_22 5 t22_22_22 = [] := by decide +kernel
abbrev p22_22_23 := refine p22_22 (4,false) (some ⟨true,true,5⟩)
def t22_22_23 : PartialAudit := .closed (.split 17 (5,false) (byMove [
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
theorem c22_22_23 : canonicalCheck 89 p22_22_23 6 t22_22_23 = true := by decide +kernel
theorem nr22_22_23 : canonicalResiduals p22_22_23 6 t22_22_23 = [] := by decide +kernel
def k22_22 : Move → PartialAudit := byPartialMove [t22_22_00,t22_22_01,t22_22_02,t22_22_03,t22_22_04,t22_22_05,t22_22_06,t22_22_07,t22_22_08,t22_22_09,t22_22_10,t22_22_11,t22_22_12,t22_22_13,t22_22_14,t22_22_15,t22_22_16,t22_22_17,t22_22_18,t22_22_19,t22_22_20,t22_22_21,t22_22_22,t22_22_23]
def t22_22 : PartialAudit := .split 16 (4,false) k22_22
theorem q22_22 : zipQueryOK 89 p22_22 16 (4,false) = true := by decide
theorem ck22_22 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p22_22 (4,false) (some m)) (max 5 (m.next.val+1)) (k22_22 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_22_00
  · exact c22_22_06
  · exact c22_22_12
  · exact c22_22_18
  · exact c22_22_01
  · exact c22_22_07
  · exact c22_22_13
  · exact c22_22_19
  · exact c22_22_02
  · exact c22_22_08
  · exact c22_22_14
  · exact c22_22_20
  · exact c22_22_03
  · exact c22_22_09
  · exact c22_22_15
  · exact c22_22_21
  · exact c22_22_04
  · exact c22_22_10
  · exact c22_22_16
  · exact c22_22_22
  · exact c22_22_05
  · exact c22_22_11
  · exact c22_22_17
  · exact c22_22_23
theorem c22_22 : canonicalCheck 89 p22_22 5 t22_22 = true := by
  simp only [t22_22,canonicalCheck,q22_22,Bool.true_and]
  exact allMoves_of _ ck22_22
theorem nr22_22 : canonicalResiduals p22_22 5 t22_22 = [] := by
  unfold t22_22
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_22_00
  · exact nr22_22_06
  · exact nr22_22_12
  · exact nr22_22_18
  · exact nr22_22_01
  · exact nr22_22_07
  · exact nr22_22_13
  · exact nr22_22_19
  · exact nr22_22_02
  · exact nr22_22_08
  · exact nr22_22_14
  · exact nr22_22_20
  · exact nr22_22_03
  · exact nr22_22_09
  · exact nr22_22_15
  · exact nr22_22_21
  · exact nr22_22_04
  · exact nr22_22_10
  · exact nr22_22_16
  · exact nr22_22_22
  · exact nr22_22_05
  · exact nr22_22_11
  · exact nr22_22_17
  · exact nr22_22_23
end BB6.Agent19Raw40.Raw40C1LC1RA
