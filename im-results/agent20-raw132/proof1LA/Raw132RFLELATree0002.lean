import PackedCut
import Raw132RFLELATree0003
import Raw132RFLELATree0004
import Raw132RFLELATree0005
import Raw132RFLELATree0006
import Raw132RFLELATree0007
import Raw132RFLELATree0008
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0002
def tree : Cut := .split 10 (0,true) (byCutMove [
.closed (.cycle 0 11 true (0)),
.closed (.cycle 1 10 true (1)),
.closed (.cycle 2 9 true (2)),
.closed (.cycle 3 8 true (3)),
Raw132RFLELATree0003.tree,
.closed (.cycle 18 6 false (0)),
.closed (.cycle 0 11 true (0)),
.closed (.cycle 1 10 true (1)),
.closed (.cycle 2 9 true (2)),
.closed (.cycle 3 8 true (3)),
.closed (.cycle 4 7 true (4)),
.closed (.cycle 5 6 false (5)),
.closed (.cycle 18 3 false (0)),
Raw132RFLELATree0004.tree,
Raw132RFLELATree0005.tree,
Raw132RFLELATree0006.tree,
Raw132RFLELATree0007.tree,
.closed (.cycle 18 6 false (0)),
.closed (.cycle 0 11 true (0)),
.closed (.cycle 1 10 true (1)),
.closed (.cycle 2 9 true (2)),
.closed (.cycle 3 8 true (3)),
.closed (.cycle 4 7 true (4)),
Raw132RFLELATree0008.tree])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 0, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 0, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 10 = some (⟨⟨0,25,0⟩,(4)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0004.checked
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0005.checked
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0006.checked
  · decide
  · exact Raw132RFLELATree0003.checked
  · decide
  · exact Raw132RFLELATree0007.checked
  · decide
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0008.checked
end Raw132RFLELATree0002
end BB6.Agent20Raw132RFLELA
