import PackedCut
import Raw132RFLELATree0066
import Raw132RFLELATree0067
import Raw132RFLELATree0068
import Raw132RFLELATree0069
import Raw132RFLELATree0070
import Raw132RFLELATree0071
import Raw132RFLELATree0072
import Raw132RFLELATree0073
import Raw132RFLELATree0074
import Raw132RFLELATree0075
import Raw132RFLELATree0076
import Raw132RFLELATree0077
import Raw132RFLELATree0078
import Raw132RFLELATree0079
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0065
def tree : Cut := .split 12 (2,true) (byCutMove [
Raw132RFLELATree0066.tree,
.closed (.cycle 18 3 false (0)),
.closed (.cycle 7 10 false (5)),
Raw132RFLELATree0067.tree,
Raw132RFLELATree0068.tree,
.closed (.cycle 17 6 false (1)),
Raw132RFLELATree0069.tree,
.closed (.cycle 1 15 true (1)),
.closed (.cycle 2 12 true (2)),
Raw132RFLELATree0070.tree,
Raw132RFLELATree0071.tree,
.closed (.cycle 24 7 false (2)),
Raw132RFLELATree0072.tree,
.closed (.cycle 18 3 false (0)),
Raw132RFLELATree0073.tree,
Raw132RFLELATree0074.tree,
Raw132RFLELATree0075.tree,
.closed (.cycle 17 6 false (1)),
Raw132RFLELATree0076.tree,
.closed (.cycle 20 5 false (2)),
.closed (.cycle 2 12 true (2)),
Raw132RFLELATree0077.tree,
Raw132RFLELATree0078.tree,
Raw132RFLELATree0079.tree])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 6, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 6, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 12 = some (⟨⟨2,27,1⟩,(4)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0066.checked
  · exact Raw132RFLELATree0069.checked
  · exact Raw132RFLELATree0072.checked
  · exact Raw132RFLELATree0076.checked
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0073.checked
  · decide
  · exact Raw132RFLELATree0067.checked
  · exact Raw132RFLELATree0070.checked
  · exact Raw132RFLELATree0074.checked
  · exact Raw132RFLELATree0077.checked
  · exact Raw132RFLELATree0068.checked
  · exact Raw132RFLELATree0071.checked
  · exact Raw132RFLELATree0075.checked
  · exact Raw132RFLELATree0078.checked
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0079.checked
end Raw132RFLELATree0065
end BB6.Agent20Raw132RFLELA
