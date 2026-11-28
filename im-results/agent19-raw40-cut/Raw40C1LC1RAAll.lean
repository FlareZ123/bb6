import Raw40C1LC1RAPart001
import Raw40C1LC1RAPart005
import Raw40C1LC1RAPart006
import Raw40C1LC1RAPart013
import Raw40C1LC1RAPart014
import Raw40C1LC1RAPart019
import Raw40C1LC1RAPart020
import Raw40C1LC1RAPart026
import Raw40C1LC1RAPart027
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier
abbrev ptop := p
def ktop : Move → PartialAudit := byPartialMove [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23]
def ttop : PartialAudit := .split 12 (2,true) ktop
theorem qtop : zipQueryOK 89 ptop 12 (2,true) = true := by decide
theorem cktop (m : Move) : (if m.next.val ≤ 4 then canonicalCheck 89 (refine ptop (2,true) (some m)) (max 4 (m.next.val+1)) (ktop m) else true) = true := by
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact c0
  · exact c6
  · exact c12
  · exact c18
  · exact c1
  · exact c7
  · exact c13
  · exact c19
  · exact c2
  · exact c8
  · exact c14
  · exact c20
  · exact c3
  · exact c9
  · exact c15
  · exact c21
  · exact c4
  · exact c10
  · exact c16
  · exact c22
  · rfl
  · rfl
  · rfl
  · rfl
theorem ctop : canonicalCheck 89 ptop 4 ttop = true := by
  simp only [ttop,canonicalCheck,qtop,Bool.true_and]
  exact allMoves_of _ cktop
theorem nrtop : canonicalResiduals ptop 4 ttop = [] := by
  unfold ttop
  apply noresSplit
  intro m h
  rcases m with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact nr0
  · exact nr6
  · exact nr12
  · exact nr18
  · exact nr1
  · exact nr7
  · exact nr13
  · exact nr19
  · exact nr2
  · exact nr8
  · exact nr14
  · exact nr20
  · exact nr3
  · exact nr9
  · exact nr15
  · exact nr21
  · exact nr4
  · exact nr10
  · exact nr16
  · exact nr22
  · change 5 ≤ 4 at h; omega
  · change 5 ≤ 4 at h; omega
  · change 5 ≤ 4 at h; omega
  · change 5 ≤ 4 at h; omega

theorem nores : canonicalResiduals p 4 ttop = [] := nrtop

theorem all_quotient : ∀ m, TNFQuotientCompatible p m → WeightedBound 89 m := by
  intro m hm
  rcases canonicalSound 89 p 4 ttop (by decide) supported root nohalt ctop m hm with hb | ⟨e,he,_⟩
  · exact hb
  · rw [nores] at he; contradiction

theorem all : ∀ m, compatible p m → WeightedBound 89 m := by
  intro m hm
  exact all_quotient m (compatible_quotient hm)

#print axioms all_quotient
#print axioms all

end BB6.Agent19Raw40.Raw40C1LC1RA
