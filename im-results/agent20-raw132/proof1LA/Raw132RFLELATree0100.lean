import PackedCut
import Raw132RFLELATree0101
import Raw132RFLELATree0102
import Raw132RFLELATree0103
import Raw132RFLELATree0104
import Raw132RFLELATree0105
import Raw132RFLELATree0106
import Raw132RFLELATree0107
import Raw132RFLELATree0108
import Raw132RFLELATree0109
import Raw132RFLELATree0110
import Raw132RFLELATree0111
import Raw132RFLELATree0112
import Raw132RFLELATree0113
import Raw132RFLELATree0114
import Raw132RFLELATree0115
import Raw132RFLELATree0116
import Raw132RFLELATree0117
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0100
def tree : Cut := .split 10 (3,true) (byCutMove [
Raw132RFLELATree0101.tree,
.closed (.cycle 1 13 true (1)),
Raw132RFLELATree0102.tree,
.closed (.cycle 7 6 false (5)),
Raw132RFLELATree0103.tree,
Raw132RFLELATree0104.tree,
Raw132RFLELATree0105.tree,
Raw132RFLELATree0106.tree,
Raw132RFLELATree0107.tree,
.closed (.cycle 3 9 true (3)),
Raw132RFLELATree0108.tree,
.closed (.cycle 7 4 false (5)),
Raw132RFLELATree0109.tree,
Raw132RFLELATree0110.tree,
.closed (.cycle 10 2 false (4)),
Raw132RFLELATree0111.tree,
Raw132RFLELATree0112.tree,
Raw132RFLELATree0113.tree,
Raw132RFLELATree0114.tree,
.closed (.cycle 9 2 false (5)),
Raw132RFLELATree0115.tree,
.closed (.cycle 3 9 true (3)),
Raw132RFLELATree0116.tree,
Raw132RFLELATree0117.tree])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 14, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 14, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 10 = some (⟨⟨3,25,1⟩,(4)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0101.checked
  · exact Raw132RFLELATree0105.checked
  · exact Raw132RFLELATree0109.checked
  · exact Raw132RFLELATree0114.checked
  · decide
  · exact Raw132RFLELATree0106.checked
  · exact Raw132RFLELATree0110.checked
  · decide
  · exact Raw132RFLELATree0102.checked
  · exact Raw132RFLELATree0107.checked
  · decide
  · exact Raw132RFLELATree0115.checked
  · decide
  · decide
  · exact Raw132RFLELATree0111.checked
  · decide
  · exact Raw132RFLELATree0103.checked
  · exact Raw132RFLELATree0108.checked
  · exact Raw132RFLELATree0112.checked
  · exact Raw132RFLELATree0116.checked
  · exact Raw132RFLELATree0104.checked
  · decide
  · exact Raw132RFLELATree0113.checked
  · exact Raw132RFLELATree0117.checked
end Raw132RFLELATree0100
end BB6.Agent20Raw132RFLELA
