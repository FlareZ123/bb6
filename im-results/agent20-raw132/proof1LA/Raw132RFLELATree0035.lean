import PackedCut
import Raw132RFLELATree0036
import Raw132RFLELATree0037
import Raw132RFLELATree0038
import Raw132RFLELATree0039
import Raw132RFLELATree0040
import Raw132RFLELATree0041
import Raw132RFLELATree0042
import Raw132RFLELATree0043
import Raw132RFLELATree0044
import Raw132RFLELATree0045
import Raw132RFLELATree0046
import Raw132RFLELATree0047
import Raw132RFLELATree0048
import Raw132RFLELATree0049
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0035
def tree : Cut := .split 17 (0,true) (byCutMove [
Raw132RFLELATree0036.tree,
.closed (.cycle 21 3 false (-1)),
Raw132RFLELATree0037.tree,
Raw132RFLELATree0038.tree,
Raw132RFLELATree0039.tree,
.closed (.cycle 18 3 false (0)),
.closed (.cycle 0 19 true (0)),
Raw132RFLELATree0040.tree,
Raw132RFLELATree0041.tree,
Raw132RFLELATree0042.tree,
Raw132RFLELATree0043.tree,
.closed (.cycle 23 3 false (1)),
.closed (.cycle 20 3 false (0)),
.closed (.cycle 21 3 false (-1)),
Raw132RFLELATree0044.tree,
Raw132RFLELATree0045.tree,
Raw132RFLELATree0046.tree,
.closed (.cycle 18 3 false (0)),
.closed (.cycle 0 19 true (0)),
.closed (.cycle 21 3 false (1)),
Raw132RFLELATree0047.tree,
Raw132RFLELATree0048.tree,
Raw132RFLELATree0049.tree,
.closed (.cycle 16 2 false (2))])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 20, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 20, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 17 = some (⟨⟨0,3,1⟩,(1)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0036.checked
  · decide
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0040.checked
  · decide
  · decide
  · exact Raw132RFLELATree0037.checked
  · exact Raw132RFLELATree0041.checked
  · exact Raw132RFLELATree0044.checked
  · exact Raw132RFLELATree0047.checked
  · exact Raw132RFLELATree0038.checked
  · exact Raw132RFLELATree0042.checked
  · exact Raw132RFLELATree0045.checked
  · exact Raw132RFLELATree0048.checked
  · exact Raw132RFLELATree0039.checked
  · exact Raw132RFLELATree0043.checked
  · exact Raw132RFLELATree0046.checked
  · exact Raw132RFLELATree0049.checked
  · decide
  · decide
  · decide
  · decide
end Raw132RFLELATree0035
end BB6.Agent20Raw132RFLELA
