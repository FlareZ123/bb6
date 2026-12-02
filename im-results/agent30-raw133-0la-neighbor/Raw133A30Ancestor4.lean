import Raw133A30Ancestor4Kid00
import Raw133A30Ancestor4Kid01
import Raw133A30Ancestor4Kid02
import Raw133A30Ancestor4Kid03
import Raw133A30Ancestor4Kid04
import Raw133A30Ancestor4Kid05
import Raw133A30Ancestor4Kid06
import Raw133A30Ancestor4Kid07
import Raw133A30Ancestor4Kid08
import Raw133A30Ancestor4Kid09
import Raw133A30Ancestor4Kid10
import Raw133A30Ancestor4Kid11
import Raw133A30Ancestor4Kid12
import Raw133A30Ancestor4Kid13
import Raw133A30Ancestor4Kid14
import Raw133A30Ancestor4Kid15
import Raw133A30Ancestor4Kid16
import Raw133A30Ancestor4Kid17
import Raw133A30Ancestor4Kid18
import Raw133A30Ancestor4Kid19
import Raw133A30Ancestor4Kid20
import Raw133A30Ancestor4Kid21
import Raw133A30Ancestor4Kid22
import Raw133A30Ancestor4Kid23

namespace BB6.Agent30Raw133A4
open BB6Coverage BB6.Agent13BlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open BB6.Agent46CanonicalCut

def kids : Move → Cut := byCutMove [kid00, kid01, kid02, kid03, kid04, kid05, kid06, kid07, kid08, kid09, kid10, kid11, kid12, kid13, kid14, kid15, kid16, kid17, kid18, kid19, kid20, kid21, kid22, kid23]
theorem kids_checked (mv : Move) : check 1000 (child mv) 6 (kids mv) = true := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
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

def parentCut : Cut := .split 11 (2,true) kids
theorem parent_checked : check 1000 parent 6 parentCut = true := by
  change (BB6.Agent10ZipAudit.zipQueryOK 1000 parent 11 (2,true) &&
    BB6.Agent31ThreeHole.allMoves (fun mv =>
      if mv.next.val ≤ 6 then check 1000 (child mv) (nextCut 6 mv) (kids mv) else true)) = true
  simp only [Bool.and_eq_true]
  refine ⟨parent_query, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  have h : mv.next.val ≤ 6 := by omega
  have hc : nextCut 6 mv = 6 := by unfold nextCut; omega
  simpa only [if_pos h, hc] using kids_checked mv

def frontier := residuals parent 6 parentCut
theorem frontier_count : frontier.length = 1 := by decide +kernel
theorem frontier_mass : openMass 4 6 parentCut = 15625 := by decide +kernel
theorem frontier_exact : frontier.all (fun e => BB6.Agent31ThreeHole.tableOK e.2 targetTable) = true := by decide +kernel

theorem parent_cover_of_child (T : Nat) (hT : 1000 ≤ T)
    (hh : Cover (WeightedBound T) targetTable) :
    Cover (WeightedBound T) parent := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000 T parent 6 parentCut hT (by omega)
    parent_support parent_root parent_nohalt parent_checked
  · intro e he m' hm'
    have htab := BB6.Agent31ThreeHole.tableOK_sound _ _ (List.all_eq_true.mp frontier_exact e he)
    exact hh.sound m' (htab ▸ hm')
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible parent m hm

#print axioms parent_checked
#print axioms frontier_count
#print axioms frontier_mass
#print axioms frontier_exact
#print axioms parent_cover_of_child
end BB6.Agent30Raw133A4
