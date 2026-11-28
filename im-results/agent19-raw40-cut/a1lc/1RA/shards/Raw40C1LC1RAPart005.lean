import Raw40C1LC1RAPart001
import Raw40C1LC1RAPart002
import Raw40C1LC1RAPart003
import Raw40C1LC1RAPart004
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p4 := refine p (2,true) (some ⟨false,false,4⟩)
def k4 : Move → PartialAudit := byPartialMove [t4_00,t4_01,t4_02,t4_03,t4_04,t4_05,t4_06,t4_07,t4_08,t4_09,t4_10,t4_11,t4_12,t4_13,t4_14,t4_15,t4_16,t4_17,t4_18,t4_19,t4_20,t4_21,t4_22,t4_23]
def t4 : PartialAudit := .split 13 (4,true) k4
theorem q4 : zipQueryOK 89 p4 13 (4,true) = true := by decide
theorem ck4 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p4 (4,true) (some m)) (max 5 (m.next.val+1)) (k4 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c4_00
  · exact c4_06
  · exact c4_12
  · exact c4_18
  · exact c4_01
  · exact c4_07
  · exact c4_13
  · exact c4_19
  · exact c4_02
  · exact c4_08
  · exact c4_14
  · exact c4_20
  · exact c4_03
  · exact c4_09
  · exact c4_15
  · exact c4_21
  · exact c4_04
  · exact c4_10
  · exact c4_16
  · exact c4_22
  · exact c4_05
  · exact c4_11
  · exact c4_17
  · exact c4_23
theorem c4 : canonicalCheck 89 p4 5 t4 = true := by
  simp only [t4,canonicalCheck,q4,Bool.true_and]
  exact allMoves_of _ ck4
theorem nr4 : canonicalResiduals p4 5 t4 = [] := by
  unfold t4
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr4_00
  · exact nr4_06
  · exact nr4_12
  · exact nr4_18
  · exact nr4_01
  · exact nr4_07
  · exact nr4_13
  · exact nr4_19
  · exact nr4_02
  · exact nr4_08
  · exact nr4_14
  · exact nr4_20
  · exact nr4_03
  · exact nr4_09
  · exact nr4_15
  · exact nr4_21
  · exact nr4_04
  · exact nr4_10
  · exact nr4_16
  · exact nr4_22
  · exact nr4_05
  · exact nr4_11
  · exact nr4_17
  · exact nr4_23
end BB6.Agent19Raw40.Raw40C1LC1RA
