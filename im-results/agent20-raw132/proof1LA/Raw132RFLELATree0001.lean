import PackedCut
import Raw132RFLELATree0002
import Raw132RFLELATree0009
import Raw132RFLELATree0019
import Raw132RFLELATree0028
import Raw132RFLELATree0035
import Raw132RFLELATree0050
import Raw132RFLELATree0065
import Raw132RFLELATree0080
import Raw132RFLELATree0100
import Raw132RFLELATree0118
import Raw132RFLELATree0133
import Raw132RFLELATree0148
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0001
def tree : Cut := .split 9 (1,true) (byCutMove [
Raw132RFLELATree0002.tree,
.closed (.cycle 1 10 true (1)),
Raw132RFLELATree0009.tree,
Raw132RFLELATree0019.tree,
Raw132RFLELATree0028.tree,
Raw132RFLELATree0035.tree,
.closed (.cycle 0 10 true (0)),
.closed (.cycle 1 9 true (1)),
.closed (.cycle 2 8 true (2)),
.closed (.cycle 3 7 true (3)),
.closed (.cycle 4 6 true (4)),
.closed (.cycle 6 5 true (4)),
Raw132RFLELATree0050.tree,
Raw132RFLELATree0065.tree,
Raw132RFLELATree0080.tree,
Raw132RFLELATree0100.tree,
Raw132RFLELATree0118.tree,
Raw132RFLELATree0133.tree,
.closed (.cycle 0 10 true (0)),
.closed (.cycle 1 9 true (1)),
.closed (.cycle 2 8 true (2)),
.closed (.cycle 3 7 true (3)),
.closed (.cycle 4 6 true (4)),
Raw132RFLELATree0148.tree])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 18, 2] 6 0 startH tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 18, 2]) 0 startH 9 = some (⟨⟨1,51,0⟩,(5)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0002.checked
  · decide
  · exact Raw132RFLELATree0050.checked
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0065.checked
  · decide
  · exact Raw132RFLELATree0009.checked
  · decide
  · exact Raw132RFLELATree0080.checked
  · decide
  · exact Raw132RFLELATree0019.checked
  · decide
  · exact Raw132RFLELATree0100.checked
  · decide
  · exact Raw132RFLELATree0028.checked
  · decide
  · exact Raw132RFLELATree0118.checked
  · decide
  · exact Raw132RFLELATree0035.checked
  · decide
  · exact Raw132RFLELATree0133.checked
  · exact Raw132RFLELATree0148.checked
end Raw132RFLELATree0001
end BB6.Agent20Raw132RFLELA
