import Raw40C1LC1RAPart014
import Raw40C1LC1RAPart015
import Raw40C1LC1RAPart016
import Raw40C1LC1RAPart017
import Raw40C1LC1RAPart018
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev p16 := refine p (2,true) (some ⟨true,false,4⟩)
def k16 : Move → PartialAudit := byPartialMove [t16_00,t16_01,t16_02,t16_03,t16_04,t16_05,t16_06,t16_07,t16_08,t16_09,t16_10,t16_11,t16_12,t16_13,t16_14,t16_15,t16_16,t16_17,t16_18,t16_19,t16_20,t16_21,t16_22,t16_23]
def t16 : PartialAudit := .split 13 (4,true) k16
theorem q16 : zipQueryOK 89 p16 13 (4,true) = true := by decide
theorem ck16 (m : Move) : (if m.next.val ≤ 5 then canonicalCheck 89 (refine p16 (4,true) (some m)) (max 5 (m.next.val+1)) (k16 m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c16_00
  · exact c16_06
  · exact c16_12
  · exact c16_18
  · exact c16_01
  · exact c16_07
  · exact c16_13
  · exact c16_19
  · exact c16_02
  · exact c16_08
  · exact c16_14
  · exact c16_20
  · exact c16_03
  · exact c16_09
  · exact c16_15
  · exact c16_21
  · exact c16_04
  · exact c16_10
  · exact c16_16
  · exact c16_22
  · exact c16_05
  · exact c16_11
  · exact c16_17
  · exact c16_23
theorem c16 : canonicalCheck 89 p16 5 t16 = true := by
  simp only [t16,canonicalCheck,q16,Bool.true_and]
  exact allMoves_of _ ck16
theorem nr16 : canonicalResiduals p16 5 t16 = [] := by
  unfold t16
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr16_00
  · exact nr16_06
  · exact nr16_12
  · exact nr16_18
  · exact nr16_01
  · exact nr16_07
  · exact nr16_13
  · exact nr16_19
  · exact nr16_02
  · exact nr16_08
  · exact nr16_14
  · exact nr16_20
  · exact nr16_03
  · exact nr16_09
  · exact nr16_15
  · exact nr16_21
  · exact nr16_04
  · exact nr16_10
  · exact nr16_16
  · exact nr16_22
  · exact nr16_05
  · exact nr16_11
  · exact nr16_17
  · exact nr16_23
end BB6.Agent19Raw40.Raw40C1LC1RA
