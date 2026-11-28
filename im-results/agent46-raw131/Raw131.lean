import Raw131Kid00
import Raw131Kid01
import Raw131Kid02
import Raw131Kid03
import Raw131Kid04
import Raw131Kid05
import Raw131Kid06
import Raw131Kid07
import Raw131Kid08
import Raw131Kid09
import Raw131Kid10
import Raw131Kid11
import Raw131Kid12
import Raw131Kid13
import Raw131Kid14
import Raw131Kid15
import Raw131Kid16
import Raw131Kid17
import Raw131Kid18
import Raw131Kid19
import Raw131Kid20
import Raw131Kid21
import Raw131Kid22
import Raw131Kid23
import Raw131Adapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw131
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
def kids : Move → Cut := byCutMove [kid00,kid01,kid02,kid03,kid04,kid05,kid06,kid07,kid08,kid09,kid10,kid11,kid12,kid13,kid14,kid15,kid16,kid17,kid18,kid19,kid20,kid21,kid22,kid23]
theorem kids_checked (mv : Move) (hv : mv.next.val ≤ 5) :
    check 1000 (child mv) (nextCut 5 mv) (kids mv) = true := by
  rcases mv with ⟨w,r,q⟩
  change q.val ≤ 5 at hv
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact checked00
  · exact checked06
  · exact checked12
  · exact checked18
  · exact checked01
  · exact checked07
  · exact checked13
  · exact checked19
  · exact checked02
  · exact checked08
  · exact checked14
  · exact checked20
  · exact checked03
  · exact checked09
  · exact checked15
  · exact checked21
  · exact checked04
  · exact checked10
  · exact checked16
  · exact checked22
  · exact checked05
  · exact checked11
  · exact checked17
  · exact checked23
def parentCut : Cut := .split 4 (4,false) kids
theorem parent_checked : check 1000 parent 5 parentCut = true := by
  change (BB6.Agent10ZipAudit.zipQueryOK 1000 parent 4 (4,false) &&
    BB6.Agent31ThreeHole.allMoves (fun mv =>
      if mv.next.val ≤ 5 then check 1000 (child mv) (nextCut 5 mv) (kids mv) else true)) = true
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  by_cases h : mv.next.val ≤ 5
  · simp [h,kids_checked mv h]
  · simp [h]
def frontier := residuals parent 5 parentCut
theorem frontier_count : frontier.length = 3739 := by decide
theorem frontier_mass : openMass 8 5 parentCut = 36513671875 := by decide
theorem parent_refinement (T : Nat) (hT : 1000 ≤ T)
    (hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : compatible parent m) : WeightedBound T m :=
  bound_of_residuals 1000 T parent 5 parentCut hT (by decide) parent_support
    parent_root parent_nohalt parent_checked hrest m (compatible_quotient m hm)
#print axioms parent_refinement
#print axioms frontier_count
#print axioms frontier_mass
end BB6.Agent46Raw131
