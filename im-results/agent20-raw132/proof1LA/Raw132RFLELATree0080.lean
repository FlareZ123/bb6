import PackedCut
import Raw132RFLELATree0081
import Raw132RFLELATree0082
import Raw132RFLELATree0083
import Raw132RFLELATree0084
import Raw132RFLELATree0085
import Raw132RFLELATree0086
import Raw132RFLELATree0087
import Raw132RFLELATree0088
import Raw132RFLELATree0089
import Raw132RFLELATree0090
import Raw132RFLELATree0091
import Raw132RFLELATree0092
import Raw132RFLELATree0093
import Raw132RFLELATree0094
import Raw132RFLELATree0095
import Raw132RFLELATree0096
import Raw132RFLELATree0097
import Raw132RFLELATree0098
import Raw132RFLELATree0099
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0080
def tree : Cut := .split 10 (2,true) (byCutMove [
Raw132RFLELATree0081.tree,
Raw132RFLELATree0082.tree,
Raw132RFLELATree0083.tree,
.closed (.cycle 7 6 false (5)),
Raw132RFLELATree0084.tree,
Raw132RFLELATree0085.tree,
Raw132RFLELATree0086.tree,
Raw132RFLELATree0087.tree,
.closed (.cycle 2 10 true (2)),
Raw132RFLELATree0088.tree,
Raw132RFLELATree0089.tree,
.closed (.cycle 7 4 false (5)),
Raw132RFLELATree0090.tree,
Raw132RFLELATree0091.tree,
Raw132RFLELATree0092.tree,
Raw132RFLELATree0093.tree,
Raw132RFLELATree0094.tree,
Raw132RFLELATree0095.tree,
Raw132RFLELATree0096.tree,
.closed (.cycle 9 2 false (5)),
.closed (.cycle 2 10 true (2)),
Raw132RFLELATree0097.tree,
Raw132RFLELATree0098.tree,
Raw132RFLELATree0099.tree])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 10, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 10, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 10 = some (⟨⟨2,25,1⟩,(4)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0081.checked
  · exact Raw132RFLELATree0086.checked
  · exact Raw132RFLELATree0090.checked
  · exact Raw132RFLELATree0096.checked
  · exact Raw132RFLELATree0082.checked
  · exact Raw132RFLELATree0087.checked
  · exact Raw132RFLELATree0091.checked
  · decide
  · exact Raw132RFLELATree0083.checked
  · decide
  · exact Raw132RFLELATree0092.checked
  · decide
  · decide
  · exact Raw132RFLELATree0088.checked
  · exact Raw132RFLELATree0093.checked
  · exact Raw132RFLELATree0097.checked
  · exact Raw132RFLELATree0084.checked
  · exact Raw132RFLELATree0089.checked
  · exact Raw132RFLELATree0094.checked
  · exact Raw132RFLELATree0098.checked
  · exact Raw132RFLELATree0085.checked
  · decide
  · exact Raw132RFLELATree0095.checked
  · exact Raw132RFLELATree0099.checked
end Raw132RFLELATree0080
end BB6.Agent20Raw132RFLELA
