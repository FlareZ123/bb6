import Raw40C1LC1RAPart006
import Raw40C1LC1RAPart007
import Raw40C1LC1RAPart008
import Raw40C1LC1RAPart009
import Raw40C1LC1RAPart010
import Raw40C1LC1RAPart011
import Raw40C1LC1RAPart012
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p10 := refine p (2,true) (some ⟨false,true,4⟩)
def k10 : Move → PartialAudit := byPartialMove [t10_00,t10_01,t10_02,t10_03,t10_04,t10_05,t10_06,t10_07,t10_08,t10_09,t10_10,t10_11,t10_12,t10_13,t10_14,t10_15,t10_16,t10_17,t10_18,t10_19,t10_20,t10_21,t10_22,t10_23]
def t10 : PartialAudit := .split 13 (4,true) k10
theorem q10 : zipQueryOK 89 p10 13 (4,true) = true := by decide
theorem ck10 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p10 (4,true) (some m)) (max 5 (m.next.val+1)) (k10 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c10_00
  · exact c10_06
  · exact c10_12
  · exact c10_18
  · exact c10_01
  · exact c10_07
  · exact c10_13
  · exact c10_19
  · exact c10_02
  · exact c10_08
  · exact c10_14
  · exact c10_20
  · exact c10_03
  · exact c10_09
  · exact c10_15
  · exact c10_21
  · exact c10_04
  · exact c10_10
  · exact c10_16
  · exact c10_22
  · exact c10_05
  · exact c10_11
  · exact c10_17
  · exact c10_23
theorem c10 : canonicalCheck 89 p10 5 t10 = true := by
  simp only [t10,canonicalCheck,q10,Bool.true_and]
  exact allMoves_of _ ck10
theorem nr10 : canonicalResiduals p10 5 t10 = [] := by
  unfold t10
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr10_00
  · exact nr10_06
  · exact nr10_12
  · exact nr10_18
  · exact nr10_01
  · exact nr10_07
  · exact nr10_13
  · exact nr10_19
  · exact nr10_02
  · exact nr10_08
  · exact nr10_14
  · exact nr10_20
  · exact nr10_03
  · exact nr10_09
  · exact nr10_15
  · exact nr10_21
  · exact nr10_04
  · exact nr10_10
  · exact nr10_16
  · exact nr10_22
  · exact nr10_05
  · exact nr10_11
  · exact nr10_17
  · exact nr10_23
end BB6.Agent19Raw40.Raw40C1LC1RA
