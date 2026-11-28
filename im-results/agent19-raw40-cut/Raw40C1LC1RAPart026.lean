import Raw40C1LC1RAPart020
import Raw40C1LC1RAPart021
import Raw40C1LC1RAPart022
import Raw40C1LC1RAPart023
import Raw40C1LC1RAPart024
import Raw40C1LC1RAPart025
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p22 := refine p (2,true) (some ⟨true,true,4⟩)
def k22 : Move → PartialAudit := byPartialMove [t22_00,t22_01,t22_02,t22_03,t22_04,t22_05,t22_06,t22_07,t22_08,t22_09,t22_10,t22_11,t22_12,t22_13,t22_14,t22_15,t22_16,t22_17,t22_18,t22_19,t22_20,t22_21,t22_22,t22_23]
def t22 : PartialAudit := .split 13 (4,true) k22
theorem q22 : zipQueryOK 89 p22 13 (4,true) = true := by decide
theorem ck22 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p22 (4,true) (some m)) (max 5 (m.next.val+1)) (k22 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c22_00
  · exact c22_06
  · exact c22_12
  · exact c22_18
  · exact c22_01
  · exact c22_07
  · exact c22_13
  · exact c22_19
  · exact c22_02
  · exact c22_08
  · exact c22_14
  · exact c22_20
  · exact c22_03
  · exact c22_09
  · exact c22_15
  · exact c22_21
  · exact c22_04
  · exact c22_10
  · exact c22_16
  · exact c22_22
  · exact c22_05
  · exact c22_11
  · exact c22_17
  · exact c22_23
theorem c22 : canonicalCheck 89 p22 5 t22 = true := by
  simp only [t22,canonicalCheck,q22,Bool.true_and]
  exact allMoves_of _ ck22
theorem nr22 : canonicalResiduals p22 5 t22 = [] := by
  unfold t22
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr22_00
  · exact nr22_06
  · exact nr22_12
  · exact nr22_18
  · exact nr22_01
  · exact nr22_07
  · exact nr22_13
  · exact nr22_19
  · exact nr22_02
  · exact nr22_08
  · exact nr22_14
  · exact nr22_20
  · exact nr22_03
  · exact nr22_09
  · exact nr22_15
  · exact nr22_21
  · exact nr22_04
  · exact nr22_10
  · exact nr22_16
  · exact nr22_22
  · exact nr22_05
  · exact nr22_11
  · exact nr22_17
  · exact nr22_23
end BB6.Agent19Raw40.Raw40C1LC1RA
