import PackedCut
import Raw132RFLELATree0119
import Raw132RFLELATree0120
import Raw132RFLELATree0121
import Raw132RFLELATree0122
import Raw132RFLELATree0123
import Raw132RFLELATree0124
import Raw132RFLELATree0125
import Raw132RFLELATree0126
import Raw132RFLELATree0127
import Raw132RFLELATree0128
import Raw132RFLELATree0129
import Raw132RFLELATree0130
import Raw132RFLELATree0131
import Raw132RFLELATree0132
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0118
def tree : Cut := .split 10 (4,true) (byCutMove [
Raw132RFLELATree0119.tree,
Raw132RFLELATree0120.tree,
.closed (.cycle 2 12 true (2)),
.closed (.cycle 7 6 false (5)),
.closed (.cycle 26 7 false (0)),
Raw132RFLELATree0121.tree,
Raw132RFLELATree0122.tree,
.closed (.cycle 6 6 true (4)),
Raw132RFLELATree0123.tree,
Raw132RFLELATree0124.tree,
.closed (.cycle 4 8 true (4)),
.closed (.cycle 7 4 false (5)),
Raw132RFLELATree0125.tree,
Raw132RFLELATree0126.tree,
Raw132RFLELATree0127.tree,
.closed (.cycle 10 2 false (4)),
.closed (.cycle 22 5 false (0)),
Raw132RFLELATree0128.tree,
Raw132RFLELATree0129.tree,
.closed (.cycle 9 2 false (5)),
Raw132RFLELATree0130.tree,
Raw132RFLELATree0131.tree,
.closed (.cycle 4 8 true (4)),
Raw132RFLELATree0132.tree])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 18, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 18, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 10 = some (⟨⟨4,25,1⟩,(4)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0119.checked
  · exact Raw132RFLELATree0122.checked
  · exact Raw132RFLELATree0125.checked
  · exact Raw132RFLELATree0129.checked
  · exact Raw132RFLELATree0120.checked
  · decide
  · exact Raw132RFLELATree0126.checked
  · decide
  · decide
  · exact Raw132RFLELATree0123.checked
  · exact Raw132RFLELATree0127.checked
  · exact Raw132RFLELATree0130.checked
  · decide
  · exact Raw132RFLELATree0124.checked
  · decide
  · exact Raw132RFLELATree0131.checked
  · decide
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0121.checked
  · decide
  · exact Raw132RFLELATree0128.checked
  · exact Raw132RFLELATree0132.checked
end Raw132RFLELATree0118
end BB6.Agent20Raw132RFLELA
