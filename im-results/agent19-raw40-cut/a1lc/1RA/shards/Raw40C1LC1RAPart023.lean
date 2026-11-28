import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p22_16 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,false,4⟩)
abbrev p22_16_00 := refine p22_16 (4,false) (some ⟨false,false,0⟩)
def t22_16_00 : PartialAudit := .closed (.cycle 13 8 false (1))
theorem c22_16_00 : canonicalCheck 89 p22_16_00 5 t22_16_00 = true := by decide +kernel
theorem nr22_16_00 : canonicalResiduals p22_16_00 5 t22_16_00 = [] := by decide +kernel
abbrev p22_16_01 := refine p22_16 (4,false) (some ⟨false,false,1⟩)
def t22_16_01 : PartialAudit := .closed (.cycle 13 12 false (1))
theorem c22_16_01 : canonicalCheck 89 p22_16_01 5 t22_16_01 = true := by decide +kernel
theorem nr22_16_01 : canonicalResiduals p22_16_01 5 t22_16_01 = [] := by decide +kernel
abbrev p22_16_02 := refine p22_16 (4,false) (some ⟨false,false,2⟩)
def t22_16_02 : PartialAudit := .closed (.cycle 18 1 false (-2))
theorem c22_16_02 : canonicalCheck 89 p22_16_02 5 t22_16_02 = true := by decide +kernel
theorem nr22_16_02 : canonicalResiduals p22_16_02 5 t22_16_02 = [] := by decide +kernel
abbrev p22_16_03 := refine p22_16 (4,false) (some ⟨false,false,3⟩)
def t22_16_03 : PartialAudit := .closed (.cycle 17 1 false (-3))
theorem c22_16_03 : canonicalCheck 89 p22_16_03 5 t22_16_03 = true := by decide +kernel
theorem nr22_16_03 : canonicalResiduals p22_16_03 5 t22_16_03 = [] := by decide +kernel
abbrev p22_16_04 := refine p22_16 (4,false) (some ⟨false,false,4⟩)
def t22_16_04 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c22_16_04 : canonicalCheck 89 p22_16_04 5 t22_16_04 = true := by decide +kernel
theorem nr22_16_04 : canonicalResiduals p22_16_04 5 t22_16_04 = [] := by decide +kernel
abbrev p22_16_05 := refine p22_16 (4,false) (some ⟨false,false,5⟩)
def t22_16_05 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 13 15 false (1),
.cycle 8 14 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 9 9 false (1),
.cycle 12 7 false (1),
.cycle 7 11 false (1),
.cycle 18 1 false (-2),
.cycle 16 2 true (-3),
.last 19 (5,true),
.cycle 13 13 false (1),
.last 21 (5,true),
.cycle 13 15 false (1),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 13 10 false (1),
.cycle 13 8 false (1),
.cycle 13 12 false (1),
.cycle 8 11 false (1),
.last 19 (5,true),
.last 19 (5,true)]))
theorem c22_16_05 : canonicalCheck 89 p22_16_05 6 t22_16_05 = true := by decide +kernel
theorem nr22_16_05 : canonicalResiduals p22_16_05 6 t22_16_05 = [] := by decide +kernel
abbrev p22_16_06 := refine p22_16 (4,false) (some ⟨false,true,0⟩)
def t22_16_06 : PartialAudit := .closed (.cycle 6 11 false (1))
theorem c22_16_06 : canonicalCheck 89 p22_16_06 5 t22_16_06 = true := by decide +kernel
theorem nr22_16_06 : canonicalResiduals p22_16_06 5 t22_16_06 = [] := by decide +kernel
abbrev p22_16_07 := refine p22_16 (4,false) (some ⟨false,true,1⟩)
def t22_16_07 : PartialAudit := .closed (.cycle 14 6 true (-2))
theorem c22_16_07 : canonicalCheck 89 p22_16_07 5 t22_16_07 = true := by decide +kernel
theorem nr22_16_07 : canonicalResiduals p22_16_07 5 t22_16_07 = [] := by decide +kernel
abbrev p22_16_08 := refine p22_16 (4,false) (some ⟨false,true,2⟩)
def t22_16_08 : PartialAudit := .closed (.cycle 14 4 true (-2))
theorem c22_16_08 : canonicalCheck 89 p22_16_08 5 t22_16_08 = true := by decide +kernel
theorem nr22_16_08 : canonicalResiduals p22_16_08 5 t22_16_08 = [] := by decide +kernel
abbrev p22_16_09 := refine p22_16 (4,false) (some ⟨false,true,3⟩)
def t22_16_09 : PartialAudit := .closed (.cycle 8 9 false (1))
theorem c22_16_09 : canonicalCheck 89 p22_16_09 5 t22_16_09 = true := by decide +kernel
theorem nr22_16_09 : canonicalResiduals p22_16_09 5 t22_16_09 = [] := by decide +kernel
abbrev p22_16_10 := refine p22_16 (4,false) (some ⟨false,true,4⟩)
def t22_16_10 : PartialAudit := .closed (.cycle 15 2 true (-2))
theorem c22_16_10 : canonicalCheck 89 p22_16_10 5 t22_16_10 = true := by decide +kernel
theorem nr22_16_10 : canonicalResiduals p22_16_10 5 t22_16_10 = [] := by decide +kernel
abbrev p22_16_11 := refine p22_16 (4,false) (some ⟨false,true,5⟩)
def t22_16_11 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 13 9 false (1),
.cycle 13 13 false (1),
.cycle 19 1 false (-1),
.cycle 18 1 false (-2),
.last 19 (5,false),
.last 18 (5,false),
.cycle 6 12 true (-2),
.cycle 14 34 true (-2),
.last 35 (5,false),
.cycle 8 10 true (-2),
.last 31 (5,false),
.last 22 (5,false),
.cycle 9 9 false (1),
.cycle 12 7 false (1),
.cycle 7 11 false (1),
.cycle 18 1 false (-2),
.cycle 16 2 true (-2),
.last 18 (5,false),
.cycle 14 6 true (-2),
.cycle 10 8 true (-2),
.cycle 12 6 true (-2),
.cycle 5 13 false (1),
.cycle 14 4 true (-2),
.last 22 (5,false)]))
theorem c22_16_11 : canonicalCheck 89 p22_16_11 6 t22_16_11 = true := by decide +kernel
theorem nr22_16_11 : canonicalResiduals p22_16_11 6 t22_16_11 = [] := by decide +kernel
abbrev p22_16_12 := refine p22_16 (4,false) (some ⟨true,false,0⟩)
def t22_16_12 : PartialAudit := .closed (.cycle 9 8 false (1))
theorem c22_16_12 : canonicalCheck 89 p22_16_12 5 t22_16_12 = true := by decide +kernel
theorem nr22_16_12 : canonicalResiduals p22_16_12 5 t22_16_12 = [] := by decide +kernel
abbrev p22_16_13 := refine p22_16 (4,false) (some ⟨true,false,1⟩)
def t22_16_13 : PartialAudit := .closed (.cycle 12 6 false (1))
theorem c22_16_13 : canonicalCheck 89 p22_16_13 5 t22_16_13 = true := by decide +kernel
theorem nr22_16_13 : canonicalResiduals p22_16_13 5 t22_16_13 = [] := by decide +kernel
abbrev p22_16_14 := refine p22_16 (4,false) (some ⟨true,false,2⟩)
def t22_16_14 : PartialAudit := .closed (.cycle 7 10 false (1))
theorem c22_16_14 : canonicalCheck 89 p22_16_14 5 t22_16_14 = true := by decide +kernel
theorem nr22_16_14 : canonicalResiduals p22_16_14 5 t22_16_14 = [] := by decide +kernel
abbrev p22_16_15 := refine p22_16 (4,false) (some ⟨true,false,3⟩)
def t22_16_15 : PartialAudit := .closed (.cycle 17 1 false (-3))
theorem c22_16_15 : canonicalCheck 89 p22_16_15 5 t22_16_15 = true := by decide +kernel
theorem nr22_16_15 : canonicalResiduals p22_16_15 5 t22_16_15 = [] := by decide +kernel
abbrev p22_16_16 := refine p22_16 (4,false) (some ⟨true,false,4⟩)
def t22_16_16 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c22_16_16 : canonicalCheck 89 p22_16_16 5 t22_16_16 = true := by decide +kernel
theorem nr22_16_16 : canonicalResiduals p22_16_16 5 t22_16_16 = [] := by decide +kernel
abbrev p22_16_17 := refine p22_16 (4,false) (some ⟨true,false,5⟩)
def t22_16_17 : PartialAudit := .closed (.split 17 (5,false) (byMove [
.cycle 13 9 false (1),
.cycle 13 13 false (1),
.cycle 19 1 false (-3),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 6 12 false (1),
.cycle 14 7 false (0),
.cycle 14 5 false (0),
.cycle 8 10 false (1),
.cycle 15 3 false (-1),
.last 18 (5,true),
.cycle 9 9 false (1),
.cycle 12 7 false (1),
.cycle 7 11 false (1),
.cycle 18 1 false (-4),
.cycle 16 2 false (-2),
.cycle 17 1 false (-3),
.cycle 14 6 false (0),
.cycle 10 8 false (1),
.cycle 12 6 false (1),
.cycle 5 13 false (1),
.cycle 14 4 false (0),
.last 18 (5,true)]))
theorem c22_16_17 : canonicalCheck 89 p22_16_17 6 t22_16_17 = true := by decide +kernel
theorem nr22_16_17 : canonicalResiduals p22_16_17 6 t22_16_17 = [] := by decide +kernel
abbrev p22_16_18 := refine p22_16 (4,false) (some ⟨true,true,0⟩)
def t22_16_18 : PartialAudit := .closed (.cycle 14 5 false (0))
theorem c22_16_18 : canonicalCheck 89 p22_16_18 5 t22_16_18 = true := by decide +kernel
theorem nr22_16_18 : canonicalResiduals p22_16_18 5 t22_16_18 = [] := by decide +kernel
abbrev p22_16_19 := refine p22_16 (4,false) (some ⟨true,true,1⟩)
def t22_16_19 : PartialAudit := .closed (.cycle 10 7 false (1))
theorem c22_16_19 : canonicalCheck 89 p22_16_19 5 t22_16_19 = true := by decide +kernel
theorem nr22_16_19 : canonicalResiduals p22_16_19 5 t22_16_19 = [] := by decide +kernel
abbrev p22_16_20 := refine p22_16 (4,false) (some ⟨true,true,2⟩)
def t22_16_20 : PartialAudit := .closed (.cycle 12 5 false (1))
theorem c22_16_20 : canonicalCheck 89 p22_16_20 5 t22_16_20 = true := by decide +kernel
theorem nr22_16_20 : canonicalResiduals p22_16_20 5 t22_16_20 = [] := by decide +kernel
abbrev p22_16_21 := refine p22_16 (4,false) (some ⟨true,true,3⟩)
def t22_16_21 : PartialAudit := .closed (.cycle 5 12 false (1))
theorem c22_16_21 : canonicalCheck 89 p22_16_21 5 t22_16_21 = true := by decide +kernel
theorem nr22_16_21 : canonicalResiduals p22_16_21 5 t22_16_21 = [] := by decide +kernel
abbrev p22_16_22 := refine p22_16 (4,false) (some ⟨true,true,4⟩)
def t22_16_22 : PartialAudit := .closed (.cycle 14 3 false (0))
theorem c22_16_22 : canonicalCheck 89 p22_16_22 5 t22_16_22 = true := by decide +kernel
theorem nr22_16_22 : canonicalResiduals p22_16_22 5 t22_16_22 = [] := by decide +kernel
abbrev p22_16_23 := refine p22_16 (4,false) (some ⟨true,true,5⟩)
def t22_16_23 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 13 16 false (1),
.cycle 13 11 false (1),
.last 32 (5,false),
.cycle 13 14 false (1),
.cycle 15 3 false (-1),
.last 19 (5,false),
.cycle 13 13 false (1),
.cycle 14 34 true (-2),
.last 35 (5,false),
.cycle 13 11 false (1),
.last 31 (5,false),
.last 22 (5,false),
.cycle 6 12 false (1),
.cycle 14 7 false (0),
.cycle 14 5 false (0),
.cycle 8 10 false (1),
.cycle 15 3 false (-1),
.last 19 (5,false),
.cycle 11 7 false (1),
.cycle 13 9 false (1),
.cycle 13 7 false (1),
.cycle 14 7 false (0),
.cycle 13 5 false (1),
.last 22 (5,false)]))
theorem c22_16_23 : canonicalCheck 89 p22_16_23 6 t22_16_23 = true := by decide +kernel
theorem nr22_16_23 : canonicalResiduals p22_16_23 6 t22_16_23 = [] := by decide +kernel
def k22_16 : Move → PartialAudit := byPartialMove [t22_16_00,t22_16_01,t22_16_02,t22_16_03,t22_16_04,t22_16_05,t22_16_06,t22_16_07,t22_16_08,t22_16_09,t22_16_10,t22_16_11,t22_16_12,t22_16_13,t22_16_14,t22_16_15,t22_16_16,t22_16_17,t22_16_18,t22_16_19,t22_16_20,t22_16_21,t22_16_22,t22_16_23]
def t22_16 : PartialAudit := .split 16 (4,false) k22_16
theorem q22_16 : zipQueryOK 89 p22_16 16 (4,false) = true := by decide
theorem ck22_16 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p22_16 (4,false) (some m)) (max 5 (m.next.val+1)) (k22_16 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_16_00
  · exact c22_16_06
  · exact c22_16_12
  · exact c22_16_18
  · exact c22_16_01
  · exact c22_16_07
  · exact c22_16_13
  · exact c22_16_19
  · exact c22_16_02
  · exact c22_16_08
  · exact c22_16_14
  · exact c22_16_20
  · exact c22_16_03
  · exact c22_16_09
  · exact c22_16_15
  · exact c22_16_21
  · exact c22_16_04
  · exact c22_16_10
  · exact c22_16_16
  · exact c22_16_22
  · exact c22_16_05
  · exact c22_16_11
  · exact c22_16_17
  · exact c22_16_23
theorem c22_16 : canonicalCheck 89 p22_16 5 t22_16 = true := by
  simp only [t22_16,canonicalCheck,q22_16,Bool.true_and]
  exact allMoves_of _ ck22_16
theorem nr22_16 : canonicalResiduals p22_16 5 t22_16 = [] := by
  unfold t22_16
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_16_00
  · exact nr22_16_06
  · exact nr22_16_12
  · exact nr22_16_18
  · exact nr22_16_01
  · exact nr22_16_07
  · exact nr22_16_13
  · exact nr22_16_19
  · exact nr22_16_02
  · exact nr22_16_08
  · exact nr22_16_14
  · exact nr22_16_20
  · exact nr22_16_03
  · exact nr22_16_09
  · exact nr22_16_15
  · exact nr22_16_21
  · exact nr22_16_04
  · exact nr22_16_10
  · exact nr22_16_16
  · exact nr22_16_22
  · exact nr22_16_05
  · exact nr22_16_11
  · exact nr22_16_17
  · exact nr22_16_23
abbrev p22_17 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,false,5⟩)
abbrev p22_17_00 := refine p22_17 (5,true) (some ⟨false,false,0⟩)
def t22_17_00 : PartialAudit := .closed (.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 16777216, 524288, 1048576, 32768, 17040384, 16777216, 16777216, 8192, 16384, 32768, 21304384, 16777216, 16777216, 128, 256, 8, 262144, 16777216, 16777216, 16777216],[262144, 64, 1024, 262144, 16777216, 1048576, 16778240, 262144, 4194304, 262144, 16778240, 128, 21304384, 4096, 65536, 21304384, 21303360, 17326464, 262144, 64, 1024, 16778240, 262144, 16777216, 16777216],30146418⟩)
theorem c22_17_00 : canonicalCheck 89 p22_17_00 6 t22_17_00 = true := by decide +kernel
theorem nr22_17_00 : canonicalResiduals p22_17_00 6 t22_17_00 = [] := by decide +kernel
abbrev p22_17_01 := refine p22_17 (5,true) (some ⟨false,false,1⟩)
def t22_17_01 : PartialAudit := .closed (.cycle 9 34 true (-1))
theorem c22_17_01 : canonicalCheck 89 p22_17_01 6 t22_17_01 = true := by decide +kernel
theorem nr22_17_01 : canonicalResiduals p22_17_01 6 t22_17_01 = [] := by decide +kernel
abbrev p22_17_02 := refine p22_17 (5,true) (some ⟨false,false,2⟩)
def t22_17_02 : PartialAudit := .closed (.split 16 (4,false) (byMove [
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 64, 256, 4096, 128, 256, 8, 64, 128, 4096, 4096],[64, 64, 1024, 64, 4096, 64, 64, 64, 1024, 64, 64, 128, 4096],6176⟩,
.cycle 9 42 true (-1),
.cycle 15 2 true (-1),
.cycle 34 1 false (-2),
.last 18 (5,false),
.cycle 19 1 false (-1),
.cycle 6 50 true (-1),
.cycle 8 17 false (2),
.cycle 8 15 false (2),
.cycle 8 42 true (-1),
.last 18 (5,false),
.cycle 8 13 false (1),
.cycle 6 11 false (1),
.cycle 23 1 false (-1),
.cycle 21 1 false (-1),
.cycle 8 9 false (1),
.last 18 (5,false),
.cycle 19 1 false (-1),
.cycle 11 6 true (-1),
.cycle 10 34 true (-1),
.cycle 12 27 true (-1),
.cycle 23 1 false (-1),
.cycle 13 4 true (-1),
.last 26 (5,false)]))
theorem c22_17_02 : canonicalCheck 89 p22_17_02 6 t22_17_02 = true := by decide +kernel
theorem nr22_17_02 : canonicalResiduals p22_17_02 6 t22_17_02 = [] := by decide +kernel
abbrev p22_17_03 := refine p22_17 (5,true) (some ⟨false,false,3⟩)
def t22_17_03 : PartialAudit := .closed (.cycle 29 1 false (-3))
theorem c22_17_03 : canonicalCheck 89 p22_17_03 6 t22_17_03 = true := by decide +kernel
theorem nr22_17_03 : canonicalResiduals p22_17_03 6 t22_17_03 = [] := by decide +kernel
abbrev p22_17_04 := refine p22_17 (5,true) (some ⟨false,false,4⟩)
def t22_17_04 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 20 (4,false),
.last 32 (4,false),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 1, 524288, 1048576, 32768, 17039360, 16777216, 4096, 8192, 16384, 32768, 17043520, 16777216, 4096, 128, 256, 8, 262144, 16777216, 1, 16777216],[262144, 64, 1024, 262144, 262144, 16777216, 16777216, 262144, 4194304, 262144, 16777216, 128, 16781376, 4096, 65536, 16781376, 16781376, 17309696, 262144, 64, 1024, 16777216, 262144, 16777216, 16777216],21757778⟩,
.last 26 (4,false),
.last 18 (4,false),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 8, 524288, 1048576, 32768, 17039360, 16777216, 32768, 8192, 16384, 32768, 17043520, 16777216, 32768, 128, 256, 8, 262144, 16777216, 8, 16777216],[262144, 64, 1024, 262144, 262144, 16777216, 16777216, 262144, 4194304, 262144, 16777216, 128, 16781376, 4096, 65536, 16781376, 16781376, 17309696, 262144, 64, 1024, 16777216, 262144, 16777216, 16777216],21757778⟩,
.cycle 15 2 true (-2),
.last 18 (4,false),
.cycle 9 8 false (1),
.cycle 12 6 false (1),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.last 21 (4,false),
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 128, 524288, 1048576, 32768, 17039360, 16777216, 524288, 8192, 16384, 32768, 17043520, 16777216, 8192, 128, 256, 8, 262144, 16777216, 128, 16777216],[262144, 64, 1024, 262144, 262144, 16777216, 16777216, 262144, 4194304, 262144, 16777216, 128, 16781376, 4096, 65536, 16781376, 16781376, 17309696, 262144, 64, 1024, 16777216, 262144, 16777216, 16777216],21757778⟩,
.last 18 (4,false),
.cycle 5 12 false (1),
.last 19 (4,false),
.cycle 14 3 false (0)]))
theorem c22_17_04 : canonicalCheck 89 p22_17_04 6 t22_17_04 = true := by decide +kernel
theorem nr22_17_04 : canonicalResiduals p22_17_04 6 t22_17_04 = [] := by decide +kernel
abbrev p22_17_05 := refine p22_17 (5,true) (some ⟨false,false,5⟩)
def t22_17_05 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 0 17 false (3),
.cycle 8 13 false (1),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 0 39 false (3),
.cycle 8 25 false (2),
.cycle 18 1 false (0),
.cycle 17 1 false (-1),
.last 17 (4,false),
.cycle 26 1 true (2),
.cycle 11 26 false (2),
.last 19 (4,false),
.cycle 11 30 false (2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 21 35 false (1),
.cycle 1 29 false (3),
.cycle 8 12 false (1),
.cycle 8 10 false (1),
.last 17 (4,false),
.cycle 49 1 true (-5)]))
theorem c22_17_05 : canonicalCheck 89 p22_17_05 6 t22_17_05 = true := by decide +kernel
theorem nr22_17_05 : canonicalResiduals p22_17_05 6 t22_17_05 = [] := by decide +kernel
abbrev p22_17_06 := refine p22_17 (5,true) (some ⟨false,true,0⟩)
def t22_17_06 : PartialAudit := .closed (.cycle 6 42 true (-1))
theorem c22_17_06 : canonicalCheck 89 p22_17_06 6 t22_17_06 = true := by decide +kernel
theorem nr22_17_06 : canonicalResiduals p22_17_06 6 t22_17_06 = [] := by decide +kernel
abbrev p22_17_07 := refine p22_17 (5,true) (some ⟨false,true,1⟩)
def t22_17_07 : PartialAudit := .closed (.cycle 10 26 true (0))
theorem c22_17_07 : canonicalCheck 89 p22_17_07 6 t22_17_07 = true := by decide +kernel
theorem nr22_17_07 : canonicalResiduals p22_17_07 6 t22_17_07 = [] := by decide +kernel
abbrev p22_17_08 := refine p22_17 (5,true) (some ⟨false,true,2⟩)
def t22_17_08 : PartialAudit := .closed (.split 22 (4,false) (byMove [
.cycle 12 26 true (0),
.cycle 12 22 true (0),
.cycle 21 2 true (3),
.cycle 12 24 true (0),
.last 24 (5,false),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 1024, 4096, 4096, 128, 256, 8, 1024, 8, 4096, 4096],[64, 64, 1024, 64, 4096, 4, 1024, 64, 1024, 1024, 1024, 4, 4096],6192⟩,
.cycle 0 23 true (-1),
.cycle 15 16 true (1),
.cycle 8 19 true (-1),
.cycle 15 14 true (1),
.cycle 22 1 true (4),
.last 23 (5,false),
.cycle 18 11 true (2),
.cycle 18 7 true (2),
.cycle 18 5 true (2),
.cycle 18 9 true (2),
.last 24 (5,false),
.cycle 20 3 true (2),
.cycle 12 21 true (0),
.cycle 12 20 true (0),
.cycle 2 21 true (-1),
.cycle 15 16 true (1),
.cycle 22 1 true (4),
.last 23 (5,false)]))
theorem c22_17_08 : canonicalCheck 89 p22_17_08 6 t22_17_08 = true := by decide +kernel
theorem nr22_17_08 : canonicalResiduals p22_17_08 6 t22_17_08 = [] := by decide +kernel
abbrev p22_17_09 := refine p22_17 (5,true) (some ⟨false,true,3⟩)
def t22_17_09 : PartialAudit := .closed (.cycle 8 34 true (-1))
theorem c22_17_09 : canonicalCheck 89 p22_17_09 6 t22_17_09 = true := by decide +kernel
theorem nr22_17_09 : canonicalResiduals p22_17_09 6 t22_17_09 = [] := by decide +kernel
abbrev p22_17_10 := refine p22_17 (5,true) (some ⟨false,true,4⟩)
def t22_17_10 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.far false 5 ⟨0,[0, 1, 2, 3, 4, 4, 0, 1, 4, 4],[128, 256, 8, 262144, 1073741824, 1048576, 524288, 1048576, 32768, 1074004992, 1073741824, 128, 33554432, 67108864, 134217728, 1074004992, 1073741824, 256, 128, 256, 8, 262144, 1073741824, 1073741824, 33554432, 67108864, 134217728, 1363412032, 1073741824, 1174929536, 1073741824],[262144, 64, 1024, 262144, 1073742848, 16, 1073742848, 262144, 4194304, 262144, 1073742848, 65536, 64, 16777216, 268435456, 64, 262144, 268435456, 262144, 64, 1024, 1073742848, 262144, 16, 1363412032, 16777216, 268435456, 1363412032, 1363411008, 268435456, 1073741824],2144073554⟩,
.cycle 9 42 true (-1),
.last 18 (4,false),
.cycle 35 1 false (-3),
.last 19 (4,false),
.last 18 (4,false),
.cycle 6 50 true (-1),
.cycle 10 34 true (0),
.last 28 (4,false),
.cycle 8 42 true (-1),
.cycle 15 2 true (0),
.last 24 (4,false),
.cycle 6 11 false (1),
.cycle 12 13 false (1),
.cycle 7 15 false (1),
.cycle 8 9 false (1),
.last 19 (4,false),
.cycle 19 1 false (-1),
.cycle 11 6 true (0),
.cycle 10 34 true (0),
.last 28 (4,false),
.cycle 5 19 false (1),
.cycle 13 4 true (0),
.last 24 (4,false)]))
theorem c22_17_10 : canonicalCheck 89 p22_17_10 6 t22_17_10 = true := by decide +kernel
theorem nr22_17_10 : canonicalResiduals p22_17_10 6 t22_17_10 = [] := by decide +kernel
abbrev p22_17_11 := refine p22_17 (5,true) (some ⟨false,true,5⟩)
def t22_17_11 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 32, 4096, 32, 128, 256, 8, 32, 4096, 4096, 4096],[64, 64, 1024, 64, 4128, 32, 32, 64, 1024, 32, 32, 32, 4096],7184⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 2, 64],[33, 1, 16, 33, 33, 32, 64],80⟩,
.last 19 (4,false),
.cycle 24 1 false (0),
.cycle 0 19 true (-1),
.cycle 15 14 true (1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 32, 4096, 4, 128, 256, 8, 32, 4096, 4, 4096],[64, 64, 1024, 64, 1024, 32, 32, 64, 1024, 32, 32, 32, 4096],5136⟩,
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 8, 64],[33, 1, 16, 33, 33, 32, 64],80⟩,
.last 19 (4,false),
.cycle 18 1 true (4),
.cycle 14 17 true (0),
.last 21 (4,false),
.cycle 14 19 true (0),
.far false 1 ⟨0,[0, 0],[2, 4, 8, 33, 64, 33, 64],[33, 1, 16, 33, 33, 32, 64],80⟩,
.last 19 (4,false),
.cycle 29 1 false (5),
.cycle 14 15 true (0),
.cycle 1 18 true (-1),
.cycle 15 13 true (1),
.cycle 16 10 true (2),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c22_17_11 : canonicalCheck 89 p22_17_11 6 t22_17_11 = true := by decide +kernel
theorem nr22_17_11 : canonicalResiduals p22_17_11 6 t22_17_11 = [] := by decide +kernel
abbrev p22_17_12 := refine p22_17 (5,true) (some ⟨true,false,0⟩)
def t22_17_12 : PartialAudit := .closed (.cycle 6 9 false (1))
theorem c22_17_12 : canonicalCheck 89 p22_17_12 6 t22_17_12 = true := by decide +kernel
theorem nr22_17_12 : canonicalResiduals p22_17_12 6 t22_17_12 = [] := by decide +kernel
abbrev p22_17_13 := refine p22_17 (5,true) (some ⟨true,false,1⟩)
def t22_17_13 : PartialAudit := .closed (.cycle 12 9 false (1))
theorem c22_17_13 : canonicalCheck 89 p22_17_13 6 t22_17_13 = true := by decide +kernel
theorem nr22_17_13 : canonicalResiduals p22_17_13 6 t22_17_13 = [] := by decide +kernel
abbrev p22_17_14 := refine p22_17 (5,true) (some ⟨true,false,2⟩)
def t22_17_14 : PartialAudit := .closed (.cycle 7 11 false (1))
theorem c22_17_14 : canonicalCheck 89 p22_17_14 6 t22_17_14 = true := by decide +kernel
theorem nr22_17_14 : canonicalResiduals p22_17_14 6 t22_17_14 = [] := by decide +kernel
abbrev p22_17_15 := refine p22_17 (5,true) (some ⟨true,false,3⟩)
def t22_17_15 : PartialAudit := .closed (.cycle 8 7 false (1))
theorem c22_17_15 : canonicalCheck 89 p22_17_15 6 t22_17_15 = true := by decide +kernel
theorem nr22_17_15 : canonicalResiduals p22_17_15 6 t22_17_15 = [] := by decide +kernel
abbrev p22_17_16 := refine p22_17 (5,true) (some ⟨true,false,4⟩)
def t22_17_16 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.last 24 (4,false),
.last 28 (4,false),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 6 11 false (1),
.last 22 (4,false),
.last 20 (4,false),
.cycle 8 9 false (1),
.cycle 15 2 true (-2),
.last 18 (4,false),
.cycle 9 8 false (1),
.cycle 12 6 false (1),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.last 21 (4,false),
.cycle 10 7 false (1),
.cycle 12 5 false (1),
.cycle 5 12 false (1),
.last 19 (4,false),
.cycle 14 3 false (0)]))
theorem c22_17_16 : canonicalCheck 89 p22_17_16 6 t22_17_16 = true := by decide +kernel
theorem nr22_17_16 : canonicalResiduals p22_17_16 6 t22_17_16 = [] := by decide +kernel
abbrev p22_17_17 := refine p22_17 (5,true) (some ⟨true,false,5⟩)
def t22_17_17 : PartialAudit := .closed (.split 16 (5,false) (byMove [
.cycle 14 8 false (0),
.cycle 14 12 false (0),
.cycle 18 1 false (-2),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 6 11 false (1),
.cycle 15 6 true (-2),
.cycle 15 4 true (-2),
.cycle 8 9 false (1),
.cycle 16 2 true (-2),
.cycle 15 2 true (-2),
.cycle 9 8 false (1),
.cycle 12 6 false (1),
.cycle 7 10 false (1),
.cycle 17 1 false (-3),
.last 17 (4,false),
.cycle 16 1 false (-2),
.cycle 15 5 false (-1),
.cycle 10 7 false (1),
.cycle 12 5 false (1),
.cycle 5 12 false (1),
.cycle 15 3 false (-1),
.cycle 14 3 false (0)]))
theorem c22_17_17 : canonicalCheck 89 p22_17_17 6 t22_17_17 = true := by decide +kernel
theorem nr22_17_17 : canonicalResiduals p22_17_17 6 t22_17_17 = [] := by decide +kernel
abbrev p22_17_18 := refine p22_17 (5,true) (some ⟨true,true,0⟩)
def t22_17_18 : PartialAudit := .closed (.cycle 11 4 true (0))
theorem c22_17_18 : canonicalCheck 89 p22_17_18 6 t22_17_18 = true := by decide +kernel
theorem nr22_17_18 : canonicalResiduals p22_17_18 6 t22_17_18 = [] := by decide +kernel
abbrev p22_17_19 := refine p22_17 (5,true) (some ⟨true,true,1⟩)
def t22_17_19 : PartialAudit := .closed (.cycle 10 26 true (0))
theorem c22_17_19 : canonicalCheck 89 p22_17_19 6 t22_17_19 = true := by decide +kernel
theorem nr22_17_19 : canonicalResiduals p22_17_19 6 t22_17_19 = [] := by decide +kernel
abbrev p22_17_20 := refine p22_17 (5,true) (some ⟨true,true,2⟩)
def t22_17_20 : PartialAudit := .closed (.split 22 (4,false) (byMove [
.cycle 18 6 true (2),
.cycle 12 22 true (0),
.cycle 21 2 true (3),
.cycle 15 10 true (1),
.cycle 19 4 true (2),
.cycle 12 20 true (0),
.cycle 0 23 true (-1),
.cycle 15 16 true (1),
.cycle 12 23 true (0),
.cycle 12 18 true (0),
.cycle 22 1 true (4),
.last 23 (5,false),
.cycle 15 9 true (1),
.cycle 18 7 true (2),
.cycle 18 5 true (2),
.cycle 11 13 true (0),
.cycle 16 7 true (1),
.cycle 20 3 true (2),
.cycle 12 21 true (0),
.cycle 12 20 true (0),
.cycle 12 19 true (0),
.cycle 11 14 true (0),
.cycle 22 1 true (4),
.last 23 (5,false)]))
theorem c22_17_20 : canonicalCheck 89 p22_17_20 6 t22_17_20 = true := by decide +kernel
theorem nr22_17_20 : canonicalResiduals p22_17_20 6 t22_17_20 = [] := by decide +kernel
abbrev p22_17_21 := refine p22_17 (5,true) (some ⟨true,true,3⟩)
def t22_17_21 : PartialAudit := .closed (.cycle 5 15 false (1))
theorem c22_17_21 : canonicalCheck 89 p22_17_21 6 t22_17_21 = true := by decide +kernel
theorem nr22_17_21 : canonicalResiduals p22_17_21 6 t22_17_21 = [] := by decide +kernel
abbrev p22_17_22 := refine p22_17 (5,true) (some ⟨true,true,4⟩)
def t22_17_22 : PartialAudit := .closed (.cycle 13 2 true (0))
theorem c22_17_22 : canonicalCheck 89 p22_17_22 6 t22_17_22 = true := by decide +kernel
theorem nr22_17_22 : canonicalResiduals p22_17_22 6 t22_17_22 = [] := by decide +kernel
abbrev p22_17_23 := refine p22_17 (5,true) (some ⟨true,true,5⟩)
def t22_17_23 : PartialAudit := .closed (.split 18 (5,false) (byMove [
.cycle 16 6 true (2),
.cycle 14 16 true (0),
.last 20 (4,false),
.cycle 15 8 true (1),
.cycle 16 4 true (2),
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
.cycle 11 9 true (0),
.cycle 15 5 true (1),
.cycle 16 3 true (2),
.cycle 14 15 true (0),
.cycle 14 14 true (0),
.cycle 14 13 true (0),
.cycle 11 10 true (0),
.last 19 (4,false),
.cycle 18 1 true (4)]))
theorem c22_17_23 : canonicalCheck 89 p22_17_23 6 t22_17_23 = true := by decide +kernel
theorem nr22_17_23 : canonicalResiduals p22_17_23 6 t22_17_23 = [] := by decide +kernel
def k22_17 : Move → PartialAudit := byPartialMove [t22_17_00,t22_17_01,t22_17_02,t22_17_03,t22_17_04,t22_17_05,t22_17_06,t22_17_07,t22_17_08,t22_17_09,t22_17_10,t22_17_11,t22_17_12,t22_17_13,t22_17_14,t22_17_15,t22_17_16,t22_17_17,t22_17_18,t22_17_19,t22_17_20,t22_17_21,t22_17_22,t22_17_23]
def t22_17 : PartialAudit := .split 14 (5,true) k22_17
theorem q22_17 : zipQueryOK 89 p22_17 14 (5,true) = true := by decide
theorem ck22_17 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p22_17 (5,true) (some m)) (max 6 (m.next.val+1)) (k22_17 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_17_00
  · exact c22_17_06
  · exact c22_17_12
  · exact c22_17_18
  · exact c22_17_01
  · exact c22_17_07
  · exact c22_17_13
  · exact c22_17_19
  · exact c22_17_02
  · exact c22_17_08
  · exact c22_17_14
  · exact c22_17_20
  · exact c22_17_03
  · exact c22_17_09
  · exact c22_17_15
  · exact c22_17_21
  · exact c22_17_04
  · exact c22_17_10
  · exact c22_17_16
  · exact c22_17_22
  · exact c22_17_05
  · exact c22_17_11
  · exact c22_17_17
  · exact c22_17_23
theorem c22_17 : canonicalCheck 89 p22_17 6 t22_17 = true := by
  simp only [t22_17,canonicalCheck,q22_17,Bool.true_and]
  exact allMoves_of _ ck22_17
theorem nr22_17 : canonicalResiduals p22_17 6 t22_17 = [] := by
  unfold t22_17
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_17_00
  · exact nr22_17_06
  · exact nr22_17_12
  · exact nr22_17_18
  · exact nr22_17_01
  · exact nr22_17_07
  · exact nr22_17_13
  · exact nr22_17_19
  · exact nr22_17_02
  · exact nr22_17_08
  · exact nr22_17_14
  · exact nr22_17_20
  · exact nr22_17_03
  · exact nr22_17_09
  · exact nr22_17_15
  · exact nr22_17_21
  · exact nr22_17_04
  · exact nr22_17_10
  · exact nr22_17_16
  · exact nr22_17_22
  · exact nr22_17_05
  · exact nr22_17_11
  · exact nr22_17_17
  · exact nr22_17_23
abbrev p22_18 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,true,0⟩)
def t22_18 : PartialAudit := .closed (.cycle 11 18 true (0))
theorem c22_18 : canonicalCheck 89 p22_18 5 t22_18 = true := by decide +kernel
theorem nr22_18 : canonicalResiduals p22_18 5 t22_18 = [] := by decide +kernel
abbrev p22_19 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,true,1⟩)
def t22_19 : PartialAudit := .closed (.cycle 18 14 true (2))
theorem c22_19 : canonicalCheck 89 p22_19 5 t22_19 = true := by decide +kernel
theorem nr22_19 : canonicalResiduals p22_19 5 t22_19 = [] := by decide +kernel
abbrev p22_20 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,true,2⟩)
abbrev p22_20_00 := refine p22_20 (4,false) (some ⟨false,false,0⟩)
def t22_20_00 : PartialAudit := .closed (.cycle 14 14 true (1))
theorem c22_20_00 : canonicalCheck 89 p22_20_00 5 t22_20_00 = true := by decide +kernel
theorem nr22_20_00 : canonicalResiduals p22_20_00 5 t22_20_00 = [] := by decide +kernel
abbrev p22_20_01 := refine p22_20 (4,false) (some ⟨false,false,1⟩)
def t22_20_01 : PartialAudit := .closed (.cycle 16 14 true (1))
theorem c22_20_01 : canonicalCheck 89 p22_20_01 5 t22_20_01 = true := by decide +kernel
theorem nr22_20_01 : canonicalResiduals p22_20_01 5 t22_20_01 = [] := by decide +kernel
abbrev p22_20_02 := refine p22_20 (4,false) (some ⟨false,false,2⟩)
def t22_20_02 : PartialAudit := .closed (.cycle 25 2 true (5))
theorem c22_20_02 : canonicalCheck 89 p22_20_02 5 t22_20_02 = true := by decide +kernel
theorem nr22_20_02 : canonicalResiduals p22_20_02 5 t22_20_02 = [] := by decide +kernel
abbrev p22_20_03 := refine p22_20 (4,false) (some ⟨false,false,3⟩)
def t22_20_03 : PartialAudit := .closed (.cycle 23 6 true (3))
theorem c22_20_03 : canonicalCheck 89 p22_20_03 5 t22_20_03 = true := by decide +kernel
theorem nr22_20_03 : canonicalResiduals p22_20_03 5 t22_20_03 = [] := by decide +kernel
abbrev p22_20_04 := refine p22_20 (4,false) (some ⟨false,false,4⟩)
def t22_20_04 : PartialAudit := .closed (.cycle 15 12 true (1))
theorem c22_20_04 : canonicalCheck 89 p22_20_04 5 t22_20_04 = true := by decide +kernel
theorem nr22_20_04 : canonicalResiduals p22_20_04 5 t22_20_04 = [] := by decide +kernel
abbrev p22_20_05 := refine p22_20 (4,false) (some ⟨false,false,5⟩)
def t22_20_05 : PartialAudit := .closed (.split 27 (5,true) (byMove [
.cycle 14 15 true (1),
.cycle 16 15 true (1),
.cycle 47 1 false (-1),
.cycle 37 35 false (4),
.cycle 15 13 true (1),
.last 34 (5,false),
.cycle 0 28 true (-1),
.cycle 23 13 true (3),
.cycle 12 24 true (0),
.cycle 17 11 true (1),
.last 29 (5,false),
.last 28 (5,false),
.cycle 23 6 true (3),
.cycle 14 16 true (1),
.cycle 14 14 true (1),
.cycle 11 18 true (0),
.cycle 24 4 true (4),
.last 34 (5,false),
.cycle 16 14 true (1),
.cycle 16 13 true (1),
.cycle 16 12 true (1),
.cycle 11 19 true (0),
.cycle 26 2 true (5),
.last 28 (5,false)]))
theorem c22_20_05 : canonicalCheck 89 p22_20_05 6 t22_20_05 = true := by decide +kernel
theorem nr22_20_05 : canonicalResiduals p22_20_05 6 t22_20_05 = [] := by decide +kernel
abbrev p22_20_06 := refine p22_20 (4,false) (some ⟨false,true,0⟩)
def t22_20_06 : PartialAudit := .closed (.cycle 0 27 true (-1))
theorem c22_20_06 : canonicalCheck 89 p22_20_06 5 t22_20_06 = true := by decide +kernel
theorem nr22_20_06 : canonicalResiduals p22_20_06 5 t22_20_06 = [] := by decide +kernel
abbrev p22_20_07 := refine p22_20 (4,false) (some ⟨false,true,1⟩)
def t22_20_07 : PartialAudit := .closed (.cycle 23 12 true (3))
theorem c22_20_07 : canonicalCheck 89 p22_20_07 5 t22_20_07 = true := by decide +kernel
theorem nr22_20_07 : canonicalResiduals p22_20_07 5 t22_20_07 = [] := by decide +kernel
abbrev p22_20_08 := refine p22_20 (4,false) (some ⟨false,true,2⟩)
def t22_20_08 : PartialAudit := .closed (.cycle 12 23 true (0))
theorem c22_20_08 : canonicalCheck 89 p22_20_08 5 t22_20_08 = true := by decide +kernel
theorem nr22_20_08 : canonicalResiduals p22_20_08 5 t22_20_08 = [] := by decide +kernel
abbrev p22_20_09 := refine p22_20 (4,false) (some ⟨false,true,3⟩)
def t22_20_09 : PartialAudit := .closed (.cycle 17 10 true (1))
theorem c22_20_09 : canonicalCheck 89 p22_20_09 5 t22_20_09 = true := by decide +kernel
theorem nr22_20_09 : canonicalResiduals p22_20_09 5 t22_20_09 = [] := by decide +kernel
abbrev p22_20_10 := refine p22_20 (4,false) (some ⟨false,true,4⟩)
def t22_20_10 : PartialAudit := .closed (.cycle 26 1 true (6))
theorem c22_20_10 : canonicalCheck 89 p22_20_10 5 t22_20_10 = true := by decide +kernel
theorem nr22_20_10 : canonicalResiduals p22_20_10 5 t22_20_10 = [] := by decide +kernel
abbrev p22_20_11 := refine p22_20 (4,false) (some ⟨false,true,5⟩)
def t22_20_11 : PartialAudit := .closed (.split 27 (5,false) (byMove [
.cycle 16 14 true (1),
.cycle 16 13 true (1),
.cycle 16 12 true (1),
.cycle 11 19 true (0),
.cycle 26 2 true (6),
.last 29 (5,true),
.cycle 0 28 true (-1),
.cycle 23 13 true (3),
.cycle 21 16 true (1),
.cycle 12 23 true (0),
.cycle 26 2 true (6),
.cycle 27 1 true (7),
.cycle 16 16 true (1),
.cycle 25 4 true (5),
.cycle 16 18 true (1),
.cycle 18 10 true (1),
.last 29 (5,true),
.last 29 (5,true),
.cycle 16 14 true (1),
.cycle 1 27 true (-1),
.cycle 23 12 true (3),
.cycle 14 19 true (1),
.cycle 26 2 true (6),
.cycle 27 1 true (7)]))
theorem c22_20_11 : canonicalCheck 89 p22_20_11 6 t22_20_11 = true := by decide +kernel
theorem nr22_20_11 : canonicalResiduals p22_20_11 6 t22_20_11 = [] := by decide +kernel
abbrev p22_20_12 := refine p22_20 (4,false) (some ⟨true,false,0⟩)
def t22_20_12 : PartialAudit := .closed (.cycle 23 5 true (3))
theorem c22_20_12 : canonicalCheck 89 p22_20_12 5 t22_20_12 = true := by decide +kernel
theorem nr22_20_12 : canonicalResiduals p22_20_12 5 t22_20_12 = [] := by decide +kernel
abbrev p22_20_13 := refine p22_20 (4,false) (some ⟨true,false,1⟩)
def t22_20_13 : PartialAudit := .closed (.cycle 14 15 true (1))
theorem c22_20_13 : canonicalCheck 89 p22_20_13 5 t22_20_13 = true := by decide +kernel
theorem nr22_20_13 : canonicalResiduals p22_20_13 5 t22_20_13 = [] := by decide +kernel
abbrev p22_20_14 := refine p22_20 (4,false) (some ⟨true,false,2⟩)
def t22_20_14 : PartialAudit := .closed (.cycle 14 13 true (1))
theorem c22_20_14 : canonicalCheck 89 p22_20_14 5 t22_20_14 = true := by decide +kernel
theorem nr22_20_14 : canonicalResiduals p22_20_14 5 t22_20_14 = [] := by decide +kernel
abbrev p22_20_15 := refine p22_20 (4,false) (some ⟨true,false,3⟩)
def t22_20_15 : PartialAudit := .closed (.cycle 11 17 true (0))
theorem c22_20_15 : canonicalCheck 89 p22_20_15 5 t22_20_15 = true := by decide +kernel
theorem nr22_20_15 : canonicalResiduals p22_20_15 5 t22_20_15 = [] := by decide +kernel
abbrev p22_20_16 := refine p22_20 (4,false) (some ⟨true,false,4⟩)
def t22_20_16 : PartialAudit := .closed (.cycle 24 3 true (4))
theorem c22_20_16 : canonicalCheck 89 p22_20_16 5 t22_20_16 = true := by decide +kernel
theorem nr22_20_16 : canonicalResiduals p22_20_16 5 t22_20_16 = [] := by decide +kernel
abbrev p22_20_17 := refine p22_20 (4,false) (some ⟨true,false,5⟩)
def t22_20_17 : PartialAudit := .closed (.split 27 (5,true) (byMove [
.cycle 16 21 true (1),
.cycle 16 17 true (1),
.cycle 47 1 false (-1),
.far false 2 ⟨0,[0, 1, 0, 1],[128, 256, 8, 1280, 4096, 4096, 128, 256, 8, 1280, 1344, 4096, 4096],[64, 64, 1024, 64, 256, 1352, 256, 64, 1024, 1280, 256, 1480, 4096],6192⟩,
.cycle 16 19 true (1),
.last 34 (5,false),
.cycle 16 19 true (1),
.cycle 16 15 true (1),
.cycle 25 3 true (5),
.cycle 16 17 true (1),
.cycle 23 13 true (3),
.last 29 (5,false),
.cycle 11 17 true (0),
.cycle 23 7 true (3),
.cycle 23 5 true (3),
.cycle 19 9 true (1),
.cycle 13 15 true (1),
.last 34 (5,false),
.cycle 14 15 true (1),
.cycle 16 15 true (1),
.cycle 25 3 true (5),
.cycle 23 7 true (3),
.cycle 15 13 true (1),
.last 29 (5,false)]))
theorem c22_20_17 : canonicalCheck 89 p22_20_17 6 t22_20_17 = true := by decide +kernel
theorem nr22_20_17 : canonicalResiduals p22_20_17 6 t22_20_17 = [] := by decide +kernel
abbrev p22_20_18 := refine p22_20 (4,false) (some ⟨true,true,0⟩)
def t22_20_18 : PartialAudit := .closed (.cycle 16 13 true (1))
theorem c22_20_18 : canonicalCheck 89 p22_20_18 5 t22_20_18 = true := by decide +kernel
theorem nr22_20_18 : canonicalResiduals p22_20_18 5 t22_20_18 = [] := by decide +kernel
abbrev p22_20_19 := refine p22_20 (4,false) (some ⟨true,true,1⟩)
def t22_20_19 : PartialAudit := .closed (.cycle 16 12 true (1))
theorem c22_20_19 : canonicalCheck 89 p22_20_19 5 t22_20_19 = true := by decide +kernel
theorem nr22_20_19 : canonicalResiduals p22_20_19 5 t22_20_19 = [] := by decide +kernel
abbrev p22_20_20 := refine p22_20 (4,false) (some ⟨true,true,2⟩)
def t22_20_20 : PartialAudit := .closed (.cycle 16 11 true (1))
theorem c22_20_20 : canonicalCheck 89 p22_20_20 5 t22_20_20 = true := by decide +kernel
theorem nr22_20_20 : canonicalResiduals p22_20_20 5 t22_20_20 = [] := by decide +kernel
abbrev p22_20_21 := refine p22_20 (4,false) (some ⟨true,true,3⟩)
def t22_20_21 : PartialAudit := .closed (.cycle 11 18 true (0))
theorem c22_20_21 : canonicalCheck 89 p22_20_21 5 t22_20_21 = true := by decide +kernel
theorem nr22_20_21 : canonicalResiduals p22_20_21 5 t22_20_21 = [] := by decide +kernel
abbrev p22_20_22 := refine p22_20 (4,false) (some ⟨true,true,4⟩)
def t22_20_22 : PartialAudit := .closed (.cycle 26 1 true (6))
theorem c22_20_22 : canonicalCheck 89 p22_20_22 5 t22_20_22 = true := by decide +kernel
theorem nr22_20_22 : canonicalResiduals p22_20_22 5 t22_20_22 = [] := by decide +kernel
abbrev p22_20_23 := refine p22_20 (4,false) (some ⟨true,true,5⟩)
def t22_20_23 : PartialAudit := .closed (.split 27 (5,false) (byMove [
.cycle 14 15 true (1),
.cycle 16 15 true (1),
.cycle 25 3 true (5),
.cycle 23 7 true (3),
.cycle 15 13 true (1),
.last 28 (5,true),
.cycle 0 28 true (-1),
.cycle 23 13 true (3),
.cycle 12 24 true (0),
.cycle 17 11 true (1),
.cycle 26 2 true (6),
.cycle 27 1 true (7),
.cycle 23 6 true (3),
.cycle 14 16 true (1),
.cycle 14 14 true (1),
.cycle 11 18 true (0),
.cycle 24 4 true (4),
.last 28 (5,true),
.cycle 16 14 true (1),
.cycle 16 13 true (1),
.cycle 16 12 true (1),
.cycle 11 19 true (0),
.cycle 26 2 true (6),
.cycle 27 1 true (7)]))
theorem c22_20_23 : canonicalCheck 89 p22_20_23 6 t22_20_23 = true := by decide +kernel
theorem nr22_20_23 : canonicalResiduals p22_20_23 6 t22_20_23 = [] := by decide +kernel
def k22_20 : Move → PartialAudit := byPartialMove [t22_20_00,t22_20_01,t22_20_02,t22_20_03,t22_20_04,t22_20_05,t22_20_06,t22_20_07,t22_20_08,t22_20_09,t22_20_10,t22_20_11,t22_20_12,t22_20_13,t22_20_14,t22_20_15,t22_20_16,t22_20_17,t22_20_18,t22_20_19,t22_20_20,t22_20_21,t22_20_22,t22_20_23]
def t22_20 : PartialAudit := .split 26 (4,false) k22_20
theorem q22_20 : zipQueryOK 89 p22_20 26 (4,false) = true := by decide
theorem ck22_20 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p22_20 (4,false) (some m)) (max 5 (m.next.val+1)) (k22_20 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_20_00
  · exact c22_20_06
  · exact c22_20_12
  · exact c22_20_18
  · exact c22_20_01
  · exact c22_20_07
  · exact c22_20_13
  · exact c22_20_19
  · exact c22_20_02
  · exact c22_20_08
  · exact c22_20_14
  · exact c22_20_20
  · exact c22_20_03
  · exact c22_20_09
  · exact c22_20_15
  · exact c22_20_21
  · exact c22_20_04
  · exact c22_20_10
  · exact c22_20_16
  · exact c22_20_22
  · exact c22_20_05
  · exact c22_20_11
  · exact c22_20_17
  · exact c22_20_23
theorem c22_20 : canonicalCheck 89 p22_20 5 t22_20 = true := by
  simp only [t22_20,canonicalCheck,q22_20,Bool.true_and]
  exact allMoves_of _ ck22_20
theorem nr22_20 : canonicalResiduals p22_20 5 t22_20 = [] := by
  unfold t22_20
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_20_00
  · exact nr22_20_06
  · exact nr22_20_12
  · exact nr22_20_18
  · exact nr22_20_01
  · exact nr22_20_07
  · exact nr22_20_13
  · exact nr22_20_19
  · exact nr22_20_02
  · exact nr22_20_08
  · exact nr22_20_14
  · exact nr22_20_20
  · exact nr22_20_03
  · exact nr22_20_09
  · exact nr22_20_15
  · exact nr22_20_21
  · exact nr22_20_04
  · exact nr22_20_10
  · exact nr22_20_16
  · exact nr22_20_22
  · exact nr22_20_05
  · exact nr22_20_11
  · exact nr22_20_17
  · exact nr22_20_23
abbrev p22_21 := refine (refine p (2,true) (some ⟨true,true,4⟩)) (4,true) (some ⟨true,true,3⟩)
def t22_21 : PartialAudit := .closed (.cycle 11 4 true (0))
theorem c22_21 : canonicalCheck 89 p22_21 5 t22_21 = true := by decide +kernel
theorem nr22_21 : canonicalResiduals p22_21 5 t22_21 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
