import Raw40C1LC1RABase
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p0 := refine p (2,true) (some ⟨false,false,0⟩)
def t0 : PartialAudit := .closed (.far false 1 ⟨0,[0, 0],[2, 4, 8, 15, 64, 64, 64],[15, 1, 15, 15, 64, 64, 64],112⟩)
theorem c0 : canonicalCheck 89 p0 4 t0 = true := by decide +kernel
theorem nr0 : canonicalResiduals p0 4 t0 = [] := by decide +kernel
abbrev p1 := refine p (2,true) (some ⟨false,false,1⟩)
def t1 : PartialAudit := .closed (.cycle 9 26 true (-1))
theorem c1 : canonicalCheck 89 p1 4 t1 = true := by decide +kernel
theorem nr1 : canonicalResiduals p1 4 t1 = [] := by decide +kernel
abbrev p2 := refine p (2,true) (some ⟨false,false,2⟩)
def t2 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c2 : canonicalCheck 89 p2 4 t2 = true := by decide +kernel
theorem nr2 : canonicalResiduals p2 4 t2 = [] := by decide +kernel
abbrev p3 := refine p (2,true) (some ⟨false,false,3⟩)
def t3 : PartialAudit := .closed (.cycle 23 1 false (-3))
theorem c3 : canonicalCheck 89 p3 4 t3 = true := by decide +kernel
theorem nr3 : canonicalResiduals p3 4 t3 = [] := by decide +kernel
abbrev p4_00 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,false,0⟩)
abbrev p4_00_00 := refine p4_00 (4,false) (some ⟨false,false,0⟩)
def t4_00_00 : PartialAudit := .closed (.cycle 20 16 false (2))
theorem c4_00_00 : canonicalCheck 89 p4_00_00 5 t4_00_00 = true := by decide +kernel
theorem nr4_00_00 : canonicalResiduals p4_00_00 5 t4_00_00 = [] := by decide +kernel
abbrev p4_00_01 := refine p4_00 (4,false) (some ⟨false,false,1⟩)
def t4_00_01 : PartialAudit := .closed (.cycle 8 22 false (2))
theorem c4_00_01 : canonicalCheck 89 p4_00_01 5 t4_00_01 = true := by decide +kernel
theorem nr4_00_01 : canonicalResiduals p4_00_01 5 t4_00_01 = [] := by decide +kernel
abbrev p4_00_02 := refine p4_00 (4,false) (some ⟨false,false,2⟩)
def t4_00_02 : PartialAudit := .closed (.cycle 27 1 false (-3))
theorem c4_00_02 : canonicalCheck 89 p4_00_02 5 t4_00_02 = true := by decide +kernel
theorem nr4_00_02 : canonicalResiduals p4_00_02 5 t4_00_02 = [] := by decide +kernel
abbrev p4_00_03 := refine p4_00 (4,false) (some ⟨false,false,3⟩)
def t4_00_03 : PartialAudit := .closed (.cycle 26 1 false (-4))
theorem c4_00_03 : canonicalCheck 89 p4_00_03 5 t4_00_03 = true := by decide +kernel
theorem nr4_00_03 : canonicalResiduals p4_00_03 5 t4_00_03 = [] := by decide +kernel
abbrev p4_00_04 := refine p4_00 (4,false) (some ⟨false,false,4⟩)
def t4_00_04 : PartialAudit := .closed (.cycle 25 1 false (-3))
theorem c4_00_04 : canonicalCheck 89 p4_00_04 5 t4_00_04 = true := by decide +kernel
theorem nr4_00_04 : canonicalResiduals p4_00_04 5 t4_00_04 = [] := by decide +kernel
abbrev p4_00_05 := refine p4_00 (4,false) (some ⟨false,false,5⟩)
def t4_00_05 : PartialAudit := .closed (.split 26 (5,false) (byMove [
.cycle 0 27 false (3),
.cycle 8 23 false (2),
.cycle 28 1 false (-4),
.cycle 27 1 false (-5),
.cycle 25 2 false (-3),
.cycle 26 1 false (-4),
.cycle 11 31 false (2),
.cycle 20 43 false (2),
.cycle 28 1 false (-2),
.cycle 27 1 false (-3),
.cycle 25 2 true (-4),
.last 29 (5,true),
.cycle 20 28 false (2),
.cycle 0 30 false (3),
.cycle 20 30 false (2),
.cycle 27 1 false (-5),
.cycle 25 2 false (-3),
.cycle 26 1 false (-4),
.cycle 21 8 false (1),
.cycle 20 16 false (2),
.cycle 8 22 false (2),
.cycle 20 56 false (2),
.last 28 (5,true),
.last 29 (5,true)]))
theorem c4_00_05 : canonicalCheck 89 p4_00_05 6 t4_00_05 = true := by decide +kernel
theorem nr4_00_05 : canonicalResiduals p4_00_05 6 t4_00_05 = [] := by decide +kernel
abbrev p4_00_06 := refine p4_00 (4,false) (some ⟨false,true,0⟩)
def t4_00_06 : PartialAudit := .closed (.cycle 20 52 false (3))
theorem c4_00_06 : canonicalCheck 89 p4_00_06 5 t4_00_06 = true := by decide +kernel
theorem nr4_00_06 : canonicalResiduals p4_00_06 5 t4_00_06 = [] := by decide +kernel
abbrev p4_00_07 := refine p4_00 (4,false) (some ⟨false,true,1⟩)
def t4_00_07 : PartialAudit := .closed (.cycle 0 29 false (3))
theorem c4_00_07 : canonicalCheck 89 p4_00_07 5 t4_00_07 = true := by decide +kernel
theorem nr4_00_07 : canonicalResiduals p4_00_07 5 t4_00_07 = [] := by decide +kernel
abbrev p4_00_08 := refine p4_00 (4,false) (some ⟨false,true,2⟩)
def t4_00_08 : PartialAudit := .closed (.cycle 20 56 false (3))
theorem c4_00_08 : canonicalCheck 89 p4_00_08 5 t4_00_08 = true := by decide +kernel
theorem nr4_00_08 : canonicalResiduals p4_00_08 5 t4_00_08 = [] := by decide +kernel
abbrev p4_00_09 := refine p4_00 (4,false) (some ⟨false,true,3⟩)
def t4_00_09 : PartialAudit := .closed (.cycle 26 1 false (-2))
theorem c4_00_09 : canonicalCheck 89 p4_00_09 5 t4_00_09 = true := by decide +kernel
theorem nr4_00_09 : canonicalResiduals p4_00_09 5 t4_00_09 = [] := by decide +kernel
abbrev p4_00_10 := refine p4_00 (4,false) (some ⟨false,true,4⟩)
def t4_00_10 : PartialAudit := .closed (.cycle 0 28 false (3))
theorem c4_00_10 : canonicalCheck 89 p4_00_10 5 t4_00_10 = true := by decide +kernel
theorem nr4_00_10 : canonicalResiduals p4_00_10 5 t4_00_10 = [] := by decide +kernel
abbrev p4_00_11 := refine p4_00 (4,false) (some ⟨false,true,5⟩)
def t4_00_11 : PartialAudit := .closed (.split 26 (5,false) (byMove [
.cycle 11 31 false (2),
.cycle 20 43 false (2),
.cycle 28 1 false (-2),
.cycle 27 1 false (-3),
.cycle 25 2 true (-3),
.cycle 26 1 false (-2),
.cycle 20 60 false (3),
.cycle 41 26 true (-1),
.cycle 31 1 false (1),
.cycle 20 56 false (3),
.cycle 0 28 false (3),
.last 27 (5,true),
.cycle 20 22 false (2),
.cycle 20 20 false (2),
.cycle 20 24 false (2),
.cycle 27 1 false (-3),
.last 28 (5,true),
.cycle 26 1 false (-2),
.cycle 23 4 true (-3),
.cycle 20 52 false (3),
.cycle 0 29 false (3),
.cycle 20 26 false (2),
.cycle 20 49 false (3),
.last 27 (5,true)]))
theorem c4_00_11 : canonicalCheck 89 p4_00_11 6 t4_00_11 = true := by decide +kernel
theorem nr4_00_11 : canonicalResiduals p4_00_11 6 t4_00_11 = [] := by decide +kernel
abbrev p4_00_12 := refine p4_00 (4,false) (some ⟨true,false,0⟩)
def t4_00_12 : PartialAudit := .closed (.cycle 20 14 false (2))
theorem c4_00_12 : canonicalCheck 89 p4_00_12 5 t4_00_12 = true := by decide +kernel
theorem nr4_00_12 : canonicalResiduals p4_00_12 5 t4_00_12 = [] := by decide +kernel
abbrev p4_00_13 := refine p4_00 (4,false) (some ⟨true,false,1⟩)
def t4_00_13 : PartialAudit := .closed (.cycle 0 29 false (3))
theorem c4_00_13 : canonicalCheck 89 p4_00_13 5 t4_00_13 = true := by decide +kernel
theorem nr4_00_13 : canonicalResiduals p4_00_13 5 t4_00_13 = [] := by decide +kernel
abbrev p4_00_14 := refine p4_00 (4,false) (some ⟨true,false,2⟩)
def t4_00_14 : PartialAudit := .closed (.cycle 20 16 false (2))
theorem c4_00_14 : canonicalCheck 89 p4_00_14 5 t4_00_14 = true := by decide +kernel
theorem nr4_00_14 : canonicalResiduals p4_00_14 5 t4_00_14 = [] := by decide +kernel
abbrev p4_00_15 := refine p4_00 (4,false) (some ⟨true,false,3⟩)
def t4_00_15 : PartialAudit := .closed (.cycle 26 1 false (-4))
theorem c4_00_15 : canonicalCheck 89 p4_00_15 5 t4_00_15 = true := by decide +kernel
theorem nr4_00_15 : canonicalResiduals p4_00_15 5 t4_00_15 = [] := by decide +kernel
abbrev p4_00_16 := refine p4_00 (4,false) (some ⟨true,false,4⟩)
def t4_00_16 : PartialAudit := .closed (.cycle 25 1 false (-3))
theorem c4_00_16 : canonicalCheck 89 p4_00_16 5 t4_00_16 = true := by decide +kernel
theorem nr4_00_16 : canonicalResiduals p4_00_16 5 t4_00_16 = [] := by decide +kernel
abbrev p4_00_17 := refine p4_00 (4,false) (some ⟨true,false,5⟩)
def t4_00_17 : PartialAudit := .closed (.split 26 (5,false) (byMove [
.cycle 20 56 false (2),
.cycle 20 34 false (2),
.cycle 28 1 false (-4),
.cycle 27 1 false (-5),
.cycle 25 2 false (-3),
.cycle 26 1 false (-4),
.cycle 20 18 false (2),
.cycle 20 41 false (2),
.cycle 24 3 false (-2),
.cycle 20 16 false (2),
.cycle 20 18 false (2),
.last 27 (5,true),
.cycle 20 54 false (2),
.cycle 20 52 false (2),
.cycle 20 56 false (2),
.cycle 27 1 false (-5),
.cycle 25 2 false (-3),
.cycle 26 1 false (-4),
.cycle 23 4 false (-1),
.cycle 20 14 false (2),
.cycle 0 29 false (3),
.cycle 20 58 false (2),
.cycle 20 32 false (2),
.last 27 (5,true)]))
theorem c4_00_17 : canonicalCheck 89 p4_00_17 6 t4_00_17 = true := by decide +kernel
theorem nr4_00_17 : canonicalResiduals p4_00_17 6 t4_00_17 = [] := by decide +kernel
abbrev p4_00_18 := refine p4_00 (4,false) (some ⟨true,true,0⟩)
def t4_00_18 : PartialAudit := .closed (.cycle 20 39 false (2))
theorem c4_00_18 : canonicalCheck 89 p4_00_18 5 t4_00_18 = true := by decide +kernel
theorem nr4_00_18 : canonicalResiduals p4_00_18 5 t4_00_18 = [] := by decide +kernel
abbrev p4_00_19 := refine p4_00 (4,false) (some ⟨true,true,1⟩)
def t4_00_19 : PartialAudit := .closed (.cycle 11 29 false (2))
theorem c4_00_19 : canonicalCheck 89 p4_00_19 5 t4_00_19 = true := by decide +kernel
theorem nr4_00_19 : canonicalResiduals p4_00_19 5 t4_00_19 = [] := by decide +kernel
abbrev p4_00_20 := refine p4_00 (4,false) (some ⟨true,true,2⟩)
def t4_00_20 : PartialAudit := .closed (.cycle 20 41 false (2))
theorem c4_00_20 : canonicalCheck 89 p4_00_20 5 t4_00_20 = true := by decide +kernel
theorem nr4_00_20 : canonicalResiduals p4_00_20 5 t4_00_20 = [] := by decide +kernel
abbrev p4_00_21 := refine p4_00 (4,false) (some ⟨true,true,3⟩)
def t4_00_21 : PartialAudit := .closed (.cycle 8 19 false (2))
theorem c4_00_21 : canonicalCheck 89 p4_00_21 5 t4_00_21 = true := by decide +kernel
theorem nr4_00_21 : canonicalResiduals p4_00_21 5 t4_00_21 = [] := by decide +kernel
abbrev p4_00_22 := refine p4_00 (4,false) (some ⟨true,true,4⟩)
def t4_00_22 : PartialAudit := .closed (.cycle 22 5 false (0))
theorem c4_00_22 : canonicalCheck 89 p4_00_22 5 t4_00_22 = true := by decide +kernel
theorem nr4_00_22 : canonicalResiduals p4_00_22 5 t4_00_22 = [] := by decide +kernel
abbrev p4_00_23 := refine p4_00 (4,false) (some ⟨true,true,5⟩)
def t4_00_23 : PartialAudit := .closed (.split 26 (5,false) (byMove [
.cycle 20 18 false (2),
.cycle 20 41 false (2),
.cycle 24 3 false (-2),
.cycle 20 16 false (2),
.cycle 20 18 false (2),
.last 27 (5,true),
.cycle 20 43 false (2),
.cycle 41 26 true (-1),
.cycle 3 29 false (3),
.cycle 20 41 false (2),
.cycle 21 20 false (1),
.last 27 (5,true),
.cycle 6 21 false (2),
.cycle 23 5 false (-1),
.cycle 24 3 false (-2),
.cycle 8 19 false (2),
.cycle 20 36 false (2),
.last 27 (5,true),
.cycle 20 20 false (2),
.cycle 20 39 false (2),
.cycle 11 29 false (2),
.cycle 23 5 false (-1),
.cycle 22 5 false (0),
.last 27 (5,true)]))
theorem c4_00_23 : canonicalCheck 89 p4_00_23 6 t4_00_23 = true := by decide +kernel
theorem nr4_00_23 : canonicalResiduals p4_00_23 6 t4_00_23 = [] := by decide +kernel
def k4_00 : Move → PartialAudit := byPartialMove [t4_00_00,t4_00_01,t4_00_02,t4_00_03,t4_00_04,t4_00_05,t4_00_06,t4_00_07,t4_00_08,t4_00_09,t4_00_10,t4_00_11,t4_00_12,t4_00_13,t4_00_14,t4_00_15,t4_00_16,t4_00_17,t4_00_18,t4_00_19,t4_00_20,t4_00_21,t4_00_22,t4_00_23]
def t4_00 : PartialAudit := .split 25 (4,false) k4_00
theorem q4_00 : zipQueryOK 89 p4_00 25 (4,false) = true := by decide
theorem ck4_00 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p4_00 (4,false) (some m)) (max 5 (m.next.val+1)) (k4_00 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_00_00
  · exact c4_00_06
  · exact c4_00_12
  · exact c4_00_18
  · exact c4_00_01
  · exact c4_00_07
  · exact c4_00_13
  · exact c4_00_19
  · exact c4_00_02
  · exact c4_00_08
  · exact c4_00_14
  · exact c4_00_20
  · exact c4_00_03
  · exact c4_00_09
  · exact c4_00_15
  · exact c4_00_21
  · exact c4_00_04
  · exact c4_00_10
  · exact c4_00_16
  · exact c4_00_22
  · exact c4_00_05
  · exact c4_00_11
  · exact c4_00_17
  · exact c4_00_23
theorem c4_00 : canonicalCheck 89 p4_00 5 t4_00 = true := by
  simp only [t4_00,canonicalCheck,q4_00,Bool.true_and]
  exact allMoves_of _ ck4_00
theorem nr4_00 : canonicalResiduals p4_00 5 t4_00 = [] := by
  unfold t4_00
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_00_00
  · exact nr4_00_06
  · exact nr4_00_12
  · exact nr4_00_18
  · exact nr4_00_01
  · exact nr4_00_07
  · exact nr4_00_13
  · exact nr4_00_19
  · exact nr4_00_02
  · exact nr4_00_08
  · exact nr4_00_14
  · exact nr4_00_20
  · exact nr4_00_03
  · exact nr4_00_09
  · exact nr4_00_15
  · exact nr4_00_21
  · exact nr4_00_04
  · exact nr4_00_10
  · exact nr4_00_16
  · exact nr4_00_22
  · exact nr4_00_05
  · exact nr4_00_11
  · exact nr4_00_17
  · exact nr4_00_23
abbrev p4_01 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,false,1⟩)
def t4_01 : PartialAudit := .closed (.cycle 8 10 false (1))
theorem c4_01 : canonicalCheck 89 p4_01 5 t4_01 = true := by decide +kernel
theorem nr4_01 : canonicalResiduals p4_01 5 t4_01 = [] := by decide +kernel
abbrev p4_02 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,false,2⟩)
def t4_02 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c4_02 : canonicalCheck 89 p4_02 5 t4_02 = true := by decide +kernel
theorem nr4_02 : canonicalResiduals p4_02 5 t4_02 = [] := by decide +kernel
abbrev p4_03 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,false,3⟩)
def t4_03 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_03 : canonicalCheck 89 p4_03 5 t4_03 = true := by decide +kernel
theorem nr4_03 : canonicalResiduals p4_03 5 t4_03 = [] := by decide +kernel
abbrev p4_04 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,false,4⟩)
abbrev p4_04_00 := refine p4_04 (4,false) (some ⟨false,false,0⟩)
def t4_04_00 : PartialAudit := .closed (.cycle 0 15 false (3))
theorem c4_04_00 : canonicalCheck 89 p4_04_00 5 t4_04_00 = true := by decide +kernel
theorem nr4_04_00 : canonicalResiduals p4_04_00 5 t4_04_00 = [] := by decide +kernel
abbrev p4_04_01 := refine p4_04 (4,false) (some ⟨false,false,1⟩)
def t4_04_01 : PartialAudit := .closed (.cycle 8 11 false (1))
theorem c4_04_01 : canonicalCheck 89 p4_04_01 5 t4_04_01 = true := by decide +kernel
theorem nr4_04_01 : canonicalResiduals p4_04_01 5 t4_04_01 = [] := by decide +kernel
abbrev p4_04_02 := refine p4_04 (4,false) (some ⟨false,false,2⟩)
def t4_04_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c4_04_02 : canonicalCheck 89 p4_04_02 5 t4_04_02 = true := by decide +kernel
theorem nr4_04_02 : canonicalResiduals p4_04_02 5 t4_04_02 = [] := by decide +kernel
abbrev p4_04_03 := refine p4_04 (4,false) (some ⟨false,false,3⟩)
def t4_04_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_04_03 : canonicalCheck 89 p4_04_03 5 t4_04_03 = true := by decide +kernel
theorem nr4_04_03 : canonicalResiduals p4_04_03 5 t4_04_03 = [] := by decide +kernel
abbrev p4_04_04 := refine p4_04 (4,false) (some ⟨false,false,4⟩)
def t4_04_04 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_04_04 : canonicalCheck 89 p4_04_04 5 t4_04_04 = true := by decide +kernel
theorem nr4_04_04 : canonicalResiduals p4_04_04 5 t4_04_04 = [] := by decide +kernel
abbrev p4_04_05 := refine p4_04 (4,false) (some ⟨false,false,5⟩)
def t4_04_05 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 16 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 0 29 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 14 2 true (-3),
.last 19 (5,true),
.cycle 11 30 false (2),
.cycle 12 5 false (0),
.cycle 11 34 false (2),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 25 18 false (-1),
.cycle 1 15 false (3),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 17 (5,true),
.last 19 (5,true)]))
theorem c4_04_05 : canonicalCheck 89 p4_04_05 6 t4_04_05 = true := by decide +kernel
theorem nr4_04_05 : canonicalResiduals p4_04_05 6 t4_04_05 = [] := by decide +kernel
abbrev p4_04_06 := refine p4_04 (4,false) (some ⟨false,true,0⟩)
def t4_04_06 : PartialAudit := .closed (.cycle 0 33 false (3))
theorem c4_04_06 : canonicalCheck 89 p4_04_06 5 t4_04_06 = true := by decide +kernel
theorem nr4_04_06 : canonicalResiduals p4_04_06 5 t4_04_06 = [] := by decide +kernel
abbrev p4_04_07 := refine p4_04 (4,false) (some ⟨false,true,1⟩)
def t4_04_07 : PartialAudit := .closed (.cycle 8 21 false (2))
theorem c4_04_07 : canonicalCheck 89 p4_04_07 5 t4_04_07 = true := by decide +kernel
theorem nr4_04_07 : canonicalResiduals p4_04_07 5 t4_04_07 = [] := by decide +kernel
abbrev p4_04_08 := refine p4_04 (4,false) (some ⟨false,true,2⟩)
def t4_04_08 : PartialAudit := .closed (.cycle 16 1 false (0))
theorem c4_04_08 : canonicalCheck 89 p4_04_08 5 t4_04_08 = true := by decide +kernel
theorem nr4_04_08 : canonicalResiduals p4_04_08 5 t4_04_08 = [] := by decide +kernel
abbrev p4_04_09 := refine p4_04 (4,false) (some ⟨false,true,3⟩)
def t4_04_09 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c4_04_09 : canonicalCheck 89 p4_04_09 5 t4_04_09 = true := by decide +kernel
theorem nr4_04_09 : canonicalResiduals p4_04_09 5 t4_04_09 = [] := by decide +kernel
abbrev p4_04_10 := refine p4_04 (4,false) (some ⟨false,true,4⟩)
def t4_04_10 : PartialAudit := .closed (.cycle 24 1 true (2))
theorem c4_04_10 : canonicalCheck 89 p4_04_10 5 t4_04_10 = true := by decide +kernel
theorem nr4_04_10 : canonicalResiduals p4_04_10 5 t4_04_10 = [] := by decide +kernel
abbrev p4_04_11 := refine p4_04 (4,false) (some ⟨false,true,5⟩)
def t4_04_11 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 0 29 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 14 2 true (-2),
.cycle 15 1 false (-1),
.cycle 9 34 true (-2),
.cycle 17 22 true (-1),
.cycle 7 42 true (-2),
.cycle 16 1 false (0),
.last 17 (5,true),
.last 17 (5,true),
.cycle 11 41 false (3),
.cycle 12 5 false (0),
.cycle 11 47 false (3),
.cycle 16 1 false (-2),
.last 17 (5,true),
.cycle 15 1 false (-1),
.cycle 58 4 true (-2),
.cycle 1 33 false (3),
.cycle 8 21 false (2),
.cycle 8 9 false (1),
.last 17 (5,true),
.last 17 (5,true)]))
theorem c4_04_11 : canonicalCheck 89 p4_04_11 6 t4_04_11 = true := by decide +kernel
theorem nr4_04_11 : canonicalResiduals p4_04_11 6 t4_04_11 = [] := by decide +kernel
abbrev p4_04_12 := refine p4_04 (4,false) (some ⟨true,false,0⟩)
def t4_04_12 : PartialAudit := .closed (.cycle 11 22 false (1))
theorem c4_04_12 : canonicalCheck 89 p4_04_12 5 t4_04_12 = true := by decide +kernel
theorem nr4_04_12 : canonicalResiduals p4_04_12 5 t4_04_12 = [] := by decide +kernel
abbrev p4_04_13 := refine p4_04 (4,false) (some ⟨true,false,1⟩)
def t4_04_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c4_04_13 : canonicalCheck 89 p4_04_13 5 t4_04_13 = true := by decide +kernel
theorem nr4_04_13 : canonicalResiduals p4_04_13 5 t4_04_13 = [] := by decide +kernel
abbrev p4_04_14 := refine p4_04 (4,false) (some ⟨true,false,2⟩)
def t4_04_14 : PartialAudit := .closed (.cycle 11 26 false (1))
theorem c4_04_14 : canonicalCheck 89 p4_04_14 5 t4_04_14 = true := by decide +kernel
theorem nr4_04_14 : canonicalResiduals p4_04_14 5 t4_04_14 = [] := by decide +kernel
abbrev p4_04_15 := refine p4_04 (4,false) (some ⟨true,false,3⟩)
def t4_04_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_04_15 : canonicalCheck 89 p4_04_15 5 t4_04_15 = true := by decide +kernel
theorem nr4_04_15 : canonicalResiduals p4_04_15 5 t4_04_15 = [] := by decide +kernel
abbrev p4_04_16 := refine p4_04 (4,false) (some ⟨true,false,4⟩)
def t4_04_16 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_04_16 : canonicalCheck 89 p4_04_16 5 t4_04_16 = true := by decide +kernel
theorem nr4_04_16 : canonicalResiduals p4_04_16 5 t4_04_16 = [] := by decide +kernel
abbrev p4_04_17 := refine p4_04 (4,false) (some ⟨true,false,5⟩)
def t4_04_17 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 13 7 false (-1),
.cycle 24 38 false (0),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 11 30 false (1),
.cycle 20 35 false (1),
.cycle 14 3 false (-2),
.cycle 11 26 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-4),
.cycle 14 2 false (-2),
.cycle 15 1 false (-3),
.cycle 14 4 false (-2),
.cycle 11 22 false (1),
.cycle 12 4 false (0),
.cycle 5 11 false (1),
.cycle 13 4 false (-1),
.last 16 (5,true)]))
theorem c4_04_17 : canonicalCheck 89 p4_04_17 6 t4_04_17 = true := by decide +kernel
theorem nr4_04_17 : canonicalResiduals p4_04_17 6 t4_04_17 = [] := by decide +kernel
abbrev p4_04_18 := refine p4_04 (4,false) (some ⟨true,true,0⟩)
def t4_04_18 : PartialAudit := .closed (.cycle 18 29 false (1))
theorem c4_04_18 : canonicalCheck 89 p4_04_18 5 t4_04_18 = true := by decide +kernel
theorem nr4_04_18 : canonicalResiduals p4_04_18 5 t4_04_18 = [] := by decide +kernel
abbrev p4_04_19 := refine p4_04 (4,false) (some ⟨true,true,1⟩)
def t4_04_19 : PartialAudit := .closed (.cycle 1 25 false (3))
theorem c4_04_19 : canonicalCheck 89 p4_04_19 5 t4_04_19 = true := by decide +kernel
theorem nr4_04_19 : canonicalResiduals p4_04_19 5 t4_04_19 = [] := by decide +kernel
abbrev p4_04_20 := refine p4_04 (4,false) (some ⟨true,true,2⟩)
def t4_04_20 : PartialAudit := .closed (.cycle 8 10 false (1))
theorem c4_04_20 : canonicalCheck 89 p4_04_20 5 t4_04_20 = true := by decide +kernel
theorem nr4_04_20 : canonicalResiduals p4_04_20 5 t4_04_20 = [] := by decide +kernel
abbrev p4_04_21 := refine p4_04 (4,false) (some ⟨true,true,3⟩)
def t4_04_21 : PartialAudit := .closed (.cycle 8 8 false (1))
theorem c4_04_21 : canonicalCheck 89 p4_04_21 5 t4_04_21 = true := by decide +kernel
theorem nr4_04_21 : canonicalResiduals p4_04_21 5 t4_04_21 = [] := by decide +kernel
abbrev p4_04_22 := refine p4_04 (4,false) (some ⟨true,true,4⟩)
def t4_04_22 : PartialAudit := .closed (.cycle 47 1 true (-5))
theorem c4_04_22 : canonicalCheck 89 p4_04_22 5 t4_04_22 = true := by decide +kernel
theorem nr4_04_22 : canonicalResiduals p4_04_22 5 t4_04_22 = [] := by decide +kernel
abbrev p4_04_23 := refine p4_04 (4,false) (some ⟨true,true,5⟩)
def t4_04_23 : PartialAudit := .closed (.split 15 (5,false) (byMove [
.cycle 11 30 false (1),
.cycle 20 35 false (1),
.cycle 14 3 false (-1),
.cycle 11 26 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 34 true (-2),
.cycle 80 54 false (2),
.cycle 7 42 true (-2),
.cycle 8 10 false (1),
.last 17 (5,true),
.last 17 (5,true),
.cycle 6 10 false (1),
.cycle 14 5 false (-1),
.cycle 14 3 false (-1),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 11 35 false (3),
.cycle 18 29 false (1),
.cycle 2 25 false (3),
.cycle 4 12 false (2),
.last 17 (5,true),
.last 17 (5,true)]))
theorem c4_04_23 : canonicalCheck 89 p4_04_23 6 t4_04_23 = true := by decide +kernel
theorem nr4_04_23 : canonicalResiduals p4_04_23 6 t4_04_23 = [] := by decide +kernel
def k4_04 : Move → PartialAudit := byPartialMove [t4_04_00,t4_04_01,t4_04_02,t4_04_03,t4_04_04,t4_04_05,t4_04_06,t4_04_07,t4_04_08,t4_04_09,t4_04_10,t4_04_11,t4_04_12,t4_04_13,t4_04_14,t4_04_15,t4_04_16,t4_04_17,t4_04_18,t4_04_19,t4_04_20,t4_04_21,t4_04_22,t4_04_23]
def t4_04 : PartialAudit := .split 14 (4,false) k4_04
theorem q4_04 : zipQueryOK 89 p4_04 14 (4,false) = true := by decide
theorem ck4_04 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p4_04 (4,false) (some m)) (max 5 (m.next.val+1)) (k4_04 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_04_00
  · exact c4_04_06
  · exact c4_04_12
  · exact c4_04_18
  · exact c4_04_01
  · exact c4_04_07
  · exact c4_04_13
  · exact c4_04_19
  · exact c4_04_02
  · exact c4_04_08
  · exact c4_04_14
  · exact c4_04_20
  · exact c4_04_03
  · exact c4_04_09
  · exact c4_04_15
  · exact c4_04_21
  · exact c4_04_04
  · exact c4_04_10
  · exact c4_04_16
  · exact c4_04_22
  · exact c4_04_05
  · exact c4_04_11
  · exact c4_04_17
  · exact c4_04_23
theorem c4_04 : canonicalCheck 89 p4_04 5 t4_04 = true := by
  simp only [t4_04,canonicalCheck,q4_04,Bool.true_and]
  exact allMoves_of _ ck4_04
theorem nr4_04 : canonicalResiduals p4_04 5 t4_04 = [] := by
  unfold t4_04
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_04_00
  · exact nr4_04_06
  · exact nr4_04_12
  · exact nr4_04_18
  · exact nr4_04_01
  · exact nr4_04_07
  · exact nr4_04_13
  · exact nr4_04_19
  · exact nr4_04_02
  · exact nr4_04_08
  · exact nr4_04_14
  · exact nr4_04_20
  · exact nr4_04_03
  · exact nr4_04_09
  · exact nr4_04_15
  · exact nr4_04_21
  · exact nr4_04_04
  · exact nr4_04_10
  · exact nr4_04_16
  · exact nr4_04_22
  · exact nr4_04_05
  · exact nr4_04_11
  · exact nr4_04_17
  · exact nr4_04_23
abbrev p4_05 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,false,5⟩)
abbrev p4_05_00 := refine p4_05 (5,false) (some ⟨false,false,0⟩)
def t4_05_00 : PartialAudit := .closed (.cycle 0 15 false (3))
theorem c4_05_00 : canonicalCheck 89 p4_05_00 6 t4_05_00 = true := by decide +kernel
theorem nr4_05_00 : canonicalResiduals p4_05_00 6 t4_05_00 = [] := by decide +kernel
abbrev p4_05_01 := refine p4_05 (5,false) (some ⟨false,false,1⟩)
def t4_05_01 : PartialAudit := .closed (.cycle 8 11 false (1))
theorem c4_05_01 : canonicalCheck 89 p4_05_01 6 t4_05_01 = true := by decide +kernel
theorem nr4_05_01 : canonicalResiduals p4_05_01 6 t4_05_01 = [] := by decide +kernel
abbrev p4_05_02 := refine p4_05 (5,false) (some ⟨false,false,2⟩)
def t4_05_02 : PartialAudit := .closed (.cycle 16 1 false (-2))
theorem c4_05_02 : canonicalCheck 89 p4_05_02 6 t4_05_02 = true := by decide +kernel
theorem nr4_05_02 : canonicalResiduals p4_05_02 6 t4_05_02 = [] := by decide +kernel
abbrev p4_05_03 := refine p4_05 (5,false) (some ⟨false,false,3⟩)
def t4_05_03 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_05_03 : canonicalCheck 89 p4_05_03 6 t4_05_03 = true := by decide +kernel
theorem nr4_05_03 : canonicalResiduals p4_05_03 6 t4_05_03 = [] := by decide +kernel
abbrev p4_05_04 := refine p4_05 (5,false) (some ⟨false,false,4⟩)
def t4_05_04 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.cycle 0 16 false (3),
.cycle 8 12 false (1),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 25 (5,true),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 31 1 true (1),
.cycle 14 2 true (-3),
.last 27 (5,true),
.cycle 12 5 false (0),
.last 29 (5,true),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 25 (5,true),
.cycle 1 15 false (3),
.cycle 8 11 false (1),
.cycle 8 9 false (1),
.last 20 (5,true),
.cycle 13 4 false (-1)]))
theorem c4_05_04 : canonicalCheck 89 p4_05_04 6 t4_05_04 = true := by decide +kernel
theorem nr4_05_04 : canonicalResiduals p4_05_04 6 t4_05_04 = [] := by decide +kernel
abbrev p4_05_05 := refine p4_05 (5,false) (some ⟨false,false,5⟩)
def t4_05_05 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_05_05 : canonicalCheck 89 p4_05_05 6 t4_05_05 = true := by decide +kernel
theorem nr4_05_05 : canonicalResiduals p4_05_05 6 t4_05_05 = [] := by decide +kernel
abbrev p4_05_06 := refine p4_05 (5,false) (some ⟨false,true,0⟩)
def t4_05_06 : PartialAudit := .closed (.split 19 (5,true) (byMove [
.cycle 0 20 false (3),
.cycle 8 16 false (1),
.cycle 21 1 false (-1),
.cycle 20 1 false (-2),
.last 20 (4,false),
.cycle 0 33 false (3),
.cycle 0 30 true (-2),
.cycle 17 42 true (-1),
.cycle 21 1 false (1),
.cycle 20 1 false (0),
.last 20 (4,false),
.cycle 0 33 true (-2),
.last 29 (4,false),
.cycle 0 24 false (3),
.cycle 11 36 false (2),
.cycle 20 1 false (-2),
.last 20 (4,false),
.cycle 6 28 false (2),
.cycle 15 30 true (-1),
.cycle 17 42 true (-1),
.cycle 8 15 false (1),
.cycle 8 13 false (1),
.last 20 (4,false),
.cycle 45 30 true (1)]))
theorem c4_05_06 : canonicalCheck 89 p4_05_06 6 t4_05_06 = true := by decide +kernel
theorem nr4_05_06 : canonicalResiduals p4_05_06 6 t4_05_06 = [] := by decide +kernel
abbrev p4_05_07 := refine p4_05 (5,false) (some ⟨false,true,1⟩)
def t4_05_07 : PartialAudit := .closed (.split 23 (5,true) (byMove [
.cycle 0 24 false (3),
.cycle 8 20 false (2),
.cycle 25 1 false (-1),
.cycle 24 1 false (-2),
.last 24 (4,false),
.cycle 8 21 false (2),
.cycle 0 34 true (-2),
.cycle 15 42 true (-1),
.cycle 25 1 false (1),
.cycle 24 1 false (0),
.last 24 (4,false),
.cycle 12 34 true (-2),
.last 33 (4,false),
.cycle 8 24 false (2),
.cycle 20 52 false (3),
.cycle 24 1 false (-2),
.last 24 (4,false),
.last 36 (4,false),
.cycle 21 30 true (-1),
.cycle 15 42 true (-1),
.cycle 8 19 false (2),
.last 47 (4,false),
.last 24 (4,false),
.cycle 12 34 true (-2)]))
theorem c4_05_07 : canonicalCheck 89 p4_05_07 6 t4_05_07 = true := by decide +kernel
theorem nr4_05_07 : canonicalResiduals p4_05_07 6 t4_05_07 = [] := by decide +kernel
abbrev p4_05_08 := refine p4_05 (5,false) (some ⟨false,true,2⟩)
def t4_05_08 : PartialAudit := .closed (.cycle 16 1 false (0))
theorem c4_05_08 : canonicalCheck 89 p4_05_08 6 t4_05_08 = true := by decide +kernel
theorem nr4_05_08 : canonicalResiduals p4_05_08 6 t4_05_08 = [] := by decide +kernel
abbrev p4_05_09 := refine p4_05 (5,false) (some ⟨false,true,3⟩)
def t4_05_09 : PartialAudit := .closed (.cycle 15 1 false (-1))
theorem c4_05_09 : canonicalCheck 89 p4_05_09 6 t4_05_09 = true := by decide +kernel
theorem nr4_05_09 : canonicalResiduals p4_05_09 6 t4_05_09 = [] := by decide +kernel
abbrev p4_05_10 := refine p4_05 (5,false) (some ⟨false,true,4⟩)
def t4_05_10 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 25 (5,true),
.cycle 8 12 false (1),
.cycle 17 1 false (-1),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 14 2 true (-2),
.cycle 9 34 true (-2),
.cycle 17 22 true (-1),
.cycle 7 42 true (-2),
.cycle 16 1 false (0),
.cycle 25 1 true (3),
.last 20 (5,true),
.last 23 (5,true),
.cycle 12 5 false (0),
.last 25 (5,true),
.cycle 16 1 false (-2),
.cycle 15 1 false (-1),
.cycle 13 4 true (-2),
.last 21 (5,true),
.last 19 (5,true),
.last 23 (5,true),
.cycle 8 9 false (1),
.last 18 (5,true),
.last 20 (5,true)]))
theorem c4_05_10 : canonicalCheck 89 p4_05_10 6 t4_05_10 = true := by decide +kernel
theorem nr4_05_10 : canonicalResiduals p4_05_10 6 t4_05_10 = [] := by decide +kernel
abbrev p4_05_11 := refine p4_05 (5,false) (some ⟨false,true,5⟩)
def t4_05_11 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 0 23 false (3),
.cycle 46 50 true (0),
.cycle 19 1 false (1),
.cycle 18 1 false (0),
.last 18 (4,false),
.cycle 24 1 true (2),
.cycle 0 30 true (-2),
.last 21 (4,false),
.last 19 (4,false),
.cycle 28 1 false (4),
.last 22 (4,false),
.cycle 20 1 true (4),
.cycle 9 42 true (-2),
.cycle 35 1 true (1),
.cycle 7 50 true (-2),
.cycle 18 1 false (0),
.last 18 (4,false),
.cycle 16 2 true (0),
.last 20 (4,false),
.cycle 1 25 true (-2),
.cycle 39 1 true (3),
.cycle 34 11 true (0),
.last 20 (4,false),
.cycle 20 1 true (4)]))
theorem c4_05_11 : canonicalCheck 89 p4_05_11 6 t4_05_11 = true := by decide +kernel
theorem nr4_05_11 : canonicalResiduals p4_05_11 6 t4_05_11 = [] := by decide +kernel
abbrev p4_05_12 := refine p4_05 (5,false) (some ⟨true,false,0⟩)
def t4_05_12 : PartialAudit := .closed (.split 21 (5,true) (byMove [
.last 24 (4,false),
.cycle 19 50 true (-2),
.cycle 11 22 false (1),
.cycle 5 17 false (1),
.last 24 (4,false),
.cycle 11 22 false (1),
.cycle 0 32 true (-3),
.cycle 19 42 true (-1),
.cycle 3 21 false (3),
.cycle 3 19 false (3),
.last 22 (4,false),
.cycle 19 42 true (-1),
.last 24 (4,false),
.cycle 10 12 false (1),
.cycle 12 10 false (1),
.cycle 5 17 false (1),
.last 24 (4,false),
.cycle 9 16 false (1),
.cycle 17 30 true (-1),
.cycle 19 42 true (-1),
.last 28 (4,false),
.last 26 (4,false),
.last 22 (4,false),
.cycle 11 12 false (1)]))
theorem c4_05_12 : canonicalCheck 89 p4_05_12 6 t4_05_12 = true := by decide +kernel
theorem nr4_05_12 : canonicalResiduals p4_05_12 6 t4_05_12 = [] := by decide +kernel
abbrev p4_05_13 := refine p4_05 (5,false) (some ⟨true,false,1⟩)
def t4_05_13 : PartialAudit := .closed (.cycle 12 4 false (0))
theorem c4_05_13 : canonicalCheck 89 p4_05_13 6 t4_05_13 = true := by decide +kernel
theorem nr4_05_13 : canonicalResiduals p4_05_13 6 t4_05_13 = [] := by decide +kernel
abbrev p4_05_14 := refine p4_05 (5,false) (some ⟨true,false,2⟩)
def t4_05_14 : PartialAudit := .closed (.split 23 (5,true) (byMove [
.last 26 (4,false),
.cycle 21 50 true (-2),
.cycle 11 26 false (1),
.cycle 5 19 false (1),
.last 26 (4,false),
.cycle 11 26 false (1),
.cycle 0 34 true (-3),
.cycle 21 42 true (-1),
.cycle 3 23 false (3),
.cycle 3 21 false (3),
.last 24 (4,false),
.cycle 21 50 true (-1),
.last 26 (4,false),
.cycle 10 14 false (1),
.cycle 12 12 false (1),
.cycle 5 19 false (1),
.last 26 (4,false),
.cycle 7 20 false (1),
.cycle 19 30 true (-1),
.cycle 21 42 true (-1),
.last 30 (4,false),
.last 28 (4,false),
.last 24 (4,false),
.last 30 (4,false)]))
theorem c4_05_14 : canonicalCheck 89 p4_05_14 6 t4_05_14 = true := by decide +kernel
theorem nr4_05_14 : canonicalResiduals p4_05_14 6 t4_05_14 = [] := by decide +kernel
abbrev p4_05_15 := refine p4_05 (5,false) (some ⟨true,false,3⟩)
def t4_05_15 : PartialAudit := .closed (.cycle 15 1 false (-3))
theorem c4_05_15 : canonicalCheck 89 p4_05_15 6 t4_05_15 = true := by decide +kernel
theorem nr4_05_15 : canonicalResiduals p4_05_15 6 t4_05_15 = [] := by decide +kernel
abbrev p4_05_16 := refine p4_05 (5,false) (some ⟨true,false,4⟩)
def t4_05_16 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 20 (5,true),
.last 25 (5,true),
.cycle 17 1 false (-3),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 25 (5,true),
.last 21 (5,true),
.cycle 19 1 false (-1),
.last 23 (5,true),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 7 false (1),
.cycle 12 5 false (0),
.cycle 7 9 false (1),
.cycle 16 1 false (-4),
.cycle 15 1 false (-3),
.cycle 14 2 false (-2),
.last 25 (5,true),
.last 21 (5,true),
.cycle 12 4 false (0),
.cycle 5 11 false (1),
.last 17 (5,true),
.last 16 (5,true)]))
theorem c4_05_16 : canonicalCheck 89 p4_05_16 6 t4_05_16 = true := by decide +kernel
theorem nr4_05_16 : canonicalResiduals p4_05_16 6 t4_05_16 = [] := by decide +kernel
abbrev p4_05_17 := refine p4_05 (5,false) (some ⟨true,false,5⟩)
def t4_05_17 : PartialAudit := .closed (.cycle 14 1 false (-2))
theorem c4_05_17 : canonicalCheck 89 p4_05_17 6 t4_05_17 = true := by decide +kernel
theorem nr4_05_17 : canonicalResiduals p4_05_17 6 t4_05_17 = [] := by decide +kernel
abbrev p4_05_18 := refine p4_05 (5,false) (some ⟨true,true,0⟩)
def t4_05_18 : PartialAudit := .closed (.split 19 (5,true) (byMove [
.cycle 11 44 false (3),
.cycle 17 50 true (-2),
.last 21 (4,false),
.last 36 (4,false),
.last 30 (4,false),
.last 30 (4,false),
.cycle 0 30 true (-2),
.cycle 17 42 true (-1),
.cycle 8 16 false (1),
.cycle 8 14 false (1),
.last 20 (4,false),
.cycle 17 34 true (-1),
.cycle 6 14 false (1),
.last 23 (4,false),
.last 21 (4,false),
.cycle 8 12 false (1),
.last 68 (4,false),
.last 24 (4,false),
.cycle 15 30 true (-1),
.cycle 17 42 true (-1),
.cycle 2 18 false (3),
.cycle 4 16 false (2),
.last 20 (4,false),
.cycle 17 34 true (-1)]))
theorem c4_05_18 : canonicalCheck 89 p4_05_18 6 t4_05_18 = true := by decide +kernel
theorem nr4_05_18 : canonicalResiduals p4_05_18 6 t4_05_18 = [] := by decide +kernel
abbrev p4_05_19 := refine p4_05 (5,false) (some ⟨true,true,1⟩)
def t4_05_19 : PartialAudit := .closed (.split 23 (5,true) (byMove [
.far false 4 ⟨0,[0, 1, 2, 3, 2, 2, 0, 1],[128, 256, 8, 262144, 16777216, 128, 524288, 1048576, 32768, 17039360, 16777216, 524288, 8192, 16384, 32768, 17043520, 16777216, 8192, 128, 256, 8, 262144, 16777216, 128, 16777216],[262144, 64, 16777216, 262144, 1048576, 1048576, 17039360, 262144, 8, 262144, 17825800, 128, 17043520, 4096, 17076296, 17043520, 17875200, 17326464, 262144, 64, 17039368, 17039360, 1048576, 16777344, 16777216],21757778⟩,
.cycle 15 50 true (-2),
.last 25 (4,false),
.last 40 (4,false),
.cycle 1 25 false (3),
.cycle 1 25 false (3),
.cycle 0 34 true (-2),
.cycle 15 42 true (-1),
.cycle 8 20 false (2),
.cycle 8 18 false (2),
.last 24 (4,false),
.cycle 1 34 true (-2),
.last 56 (4,false),
.last 27 (4,false),
.last 25 (4,false),
.cycle 11 31 false (2),
.last 30 (4,false),
.cycle 10 36 false (2),
.cycle 21 30 true (-1),
.cycle 15 42 true (-1),
.cycle 2 22 false (3),
.cycle 4 20 false (2),
.last 24 (4,false),
.cycle 21 30 true (-1)]))
theorem c4_05_19 : canonicalCheck 89 p4_05_19 6 t4_05_19 = true := by decide +kernel
theorem nr4_05_19 : canonicalResiduals p4_05_19 6 t4_05_19 = [] := by decide +kernel
abbrev p4_05_20 := refine p4_05 (5,false) (some ⟨true,true,2⟩)
def t4_05_20 : PartialAudit := .closed (.cycle 8 10 false (1))
theorem c4_05_20 : canonicalCheck 89 p4_05_20 6 t4_05_20 = true := by decide +kernel
theorem nr4_05_20 : canonicalResiduals p4_05_20 6 t4_05_20 = [] := by decide +kernel
abbrev p4_05_21 := refine p4_05 (5,false) (some ⟨true,true,3⟩)
def t4_05_21 : PartialAudit := .closed (.cycle 8 8 false (1))
theorem c4_05_21 : canonicalCheck 89 p4_05_21 6 t4_05_21 = true := by decide +kernel
theorem nr4_05_21 : canonicalResiduals p4_05_21 6 t4_05_21 = [] := by decide +kernel
abbrev p4_05_22 := refine p4_05 (5,false) (some ⟨true,true,4⟩)
def t4_05_22 : PartialAudit := .closed (.split 15 (4,false) (byMove [
.last 25 (5,true),
.last 21 (5,true),
.cycle 19 1 false (-3),
.last 23 (5,true),
.cycle 13 3 false (-1),
.last 16 (5,true),
.cycle 9 34 true (-2),
.last 41 (5,true),
.cycle 7 42 true (-2),
.cycle 8 10 false (1),
.cycle 25 1 true (3),
.last 18 (5,true),
.cycle 6 10 false (1),
.cycle 12 9 false (0),
.last 29 (5,true),
.cycle 8 8 false (1),
.cycle 13 3 false (-1),
.last 16 (5,true),
.last 21 (5,true),
.last 19 (5,true),
.last 23 (5,true),
.cycle 4 12 false (2),
.last 18 (5,true),
.last 18 (5,true)]))
theorem c4_05_22 : canonicalCheck 89 p4_05_22 6 t4_05_22 = true := by decide +kernel
theorem nr4_05_22 : canonicalResiduals p4_05_22 6 t4_05_22 = [] := by decide +kernel
abbrev p4_05_23 := refine p4_05 (5,false) (some ⟨true,true,5⟩)
def t4_05_23 : PartialAudit := .closed (.split 17 (5,true) (byMove [
.cycle 11 7 false (1),
.cycle 19 50 true (-1),
.cycle 22 1 false (-2),
.last 21 (4,false),
.cycle 47 1 true (-5),
.cycle 47 1 true (-5),
.cycle 0 32 true (-2),
.last 21 (4,false),
.last 19 (4,false),
.cycle 3 22 false (3),
.last 22 (4,false),
.cycle 20 1 true (4),
.cycle 11 7 false (1),
.cycle 10 27 false (1),
.cycle 12 18 false (1),
.last 21 (4,false),
.last 26 (4,false),
.cycle 19 3 false (-1),
.cycle 19 30 true (-1),
.cycle 18 42 true (0),
.last 27 (4,false),
.cycle 11 25 false (2),
.last 20 (4,false),
.cycle 20 1 true (4)]))
theorem c4_05_23 : canonicalCheck 89 p4_05_23 6 t4_05_23 = true := by decide +kernel
theorem nr4_05_23 : canonicalResiduals p4_05_23 6 t4_05_23 = [] := by decide +kernel
def k4_05 : Move → PartialAudit := byPartialMove [t4_05_00,t4_05_01,t4_05_02,t4_05_03,t4_05_04,t4_05_05,t4_05_06,t4_05_07,t4_05_08,t4_05_09,t4_05_10,t4_05_11,t4_05_12,t4_05_13,t4_05_14,t4_05_15,t4_05_16,t4_05_17,t4_05_18,t4_05_19,t4_05_20,t4_05_21,t4_05_22,t4_05_23]
def t4_05 : PartialAudit := .split 14 (5,false) k4_05
theorem q4_05 : zipQueryOK 89 p4_05 14 (5,false) = true := by decide
theorem ck4_05 (m : Move) : (if m.next.val ≤ 6 then canonicalCheck 89 (refine p4_05 (5,false) (some m)) (max 6 (m.next.val+1)) (k4_05 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_05_00
  · exact c4_05_06
  · exact c4_05_12
  · exact c4_05_18
  · exact c4_05_01
  · exact c4_05_07
  · exact c4_05_13
  · exact c4_05_19
  · exact c4_05_02
  · exact c4_05_08
  · exact c4_05_14
  · exact c4_05_20
  · exact c4_05_03
  · exact c4_05_09
  · exact c4_05_15
  · exact c4_05_21
  · exact c4_05_04
  · exact c4_05_10
  · exact c4_05_16
  · exact c4_05_22
  · exact c4_05_05
  · exact c4_05_11
  · exact c4_05_17
  · exact c4_05_23
theorem c4_05 : canonicalCheck 89 p4_05 6 t4_05 = true := by
  simp only [t4_05,canonicalCheck,q4_05,Bool.true_and]
  exact allMoves_of _ ck4_05
theorem nr4_05 : canonicalResiduals p4_05 6 t4_05 = [] := by
  unfold t4_05
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_05_00
  · exact nr4_05_06
  · exact nr4_05_12
  · exact nr4_05_18
  · exact nr4_05_01
  · exact nr4_05_07
  · exact nr4_05_13
  · exact nr4_05_19
  · exact nr4_05_02
  · exact nr4_05_08
  · exact nr4_05_14
  · exact nr4_05_20
  · exact nr4_05_03
  · exact nr4_05_09
  · exact nr4_05_15
  · exact nr4_05_21
  · exact nr4_05_04
  · exact nr4_05_10
  · exact nr4_05_16
  · exact nr4_05_22
  · exact nr4_05_05
  · exact nr4_05_11
  · exact nr4_05_17
  · exact nr4_05_23
abbrev p4_06 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,true,0⟩)
def t4_06 : PartialAudit := .closed (.cycle 9 26 true (-1))
theorem c4_06 : canonicalCheck 89 p4_06 5 t4_06 = true := by decide +kernel
theorem nr4_06 : canonicalResiduals p4_06 5 t4_06 = [] := by decide +kernel
abbrev p4_07 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,true,1⟩)
def t4_07 : PartialAudit := .closed (.cycle 15 16 true (0))
theorem c4_07 : canonicalCheck 89 p4_07 5 t4_07 = true := by decide +kernel
theorem nr4_07 : canonicalResiduals p4_07 5 t4_07 = [] := by decide +kernel
abbrev p4_08 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,true,2⟩)
def t4_08 : PartialAudit := .closed (.cycle 7 34 true (-1))
theorem c4_08 : canonicalCheck 89 p4_08 5 t4_08 = true := by decide +kernel
theorem nr4_08 : canonicalResiduals p4_08 5 t4_08 = [] := by decide +kernel
abbrev p4_09 := refine (refine p (2,true) (some ⟨false,false,4⟩)) (4,true) (some ⟨false,true,3⟩)
def t4_09 : PartialAudit := .closed (.cycle 14 1 false (0))
theorem c4_09 : canonicalCheck 89 p4_09 5 t4_09 = true := by decide +kernel
theorem nr4_09 : canonicalResiduals p4_09 5 t4_09 = [] := by decide +kernel
end BB6.Agent19Raw40.Raw40C1LC1RA
