import PackedCut
import Raw132RFLELATree0149
import Raw132RFLELATree0150
import Raw132RFLELATree0151
import Raw132RFLELATree0152
import Raw132RFLELATree0153
import Raw132RFLELATree0154
import Raw132RFLELATree0155
import Raw132RFLELATree0156
import Raw132RFLELATree0157
import Raw132RFLELATree0158
import Raw132RFLELATree0159
import Raw132RFLELATree0160
import Raw132RFLELATree0161
import Raw132RFLELATree0162
import Raw132RFLELATree0163
import Raw132RFLELATree0164
import Raw132RFLELATree0165
import Raw132RFLELATree0166
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0148
def tree : Cut := .split 11 (4,true) (byCutMove [
Raw132RFLELATree0149.tree,
Raw132RFLELATree0150.tree,
Raw132RFLELATree0151.tree,
Raw132RFLELATree0152.tree,
.closed (.cycle 31 9 false (1)),
Raw132RFLELATree0153.tree,
Raw132RFLELATree0154.tree,
.closed (.cycle 9 3 true (5)),
Raw132RFLELATree0155.tree,
Raw132RFLELATree0156.tree,
.closed (.cycle 4 9 true (4)),
.closed (.cycle 8 5 true (4)),
Raw132RFLELATree0157.tree,
Raw132RFLELATree0158.tree,
Raw132RFLELATree0159.tree,
Raw132RFLELATree0160.tree,
Raw132RFLELATree0161.tree,
Raw132RFLELATree0162.tree,
Raw132RFLELATree0163.tree,
.closed (.cycle 9 3 true (5)),
Raw132RFLELATree0164.tree,
Raw132RFLELATree0165.tree,
.closed (.cycle 4 9 true (4)),
Raw132RFLELATree0166.tree])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 23, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 23, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 11 = some (⟨⟨4,51,1⟩,(5)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0149.checked
  · exact Raw132RFLELATree0154.checked
  · exact Raw132RFLELATree0157.checked
  · exact Raw132RFLELATree0163.checked
  · exact Raw132RFLELATree0150.checked
  · decide
  · exact Raw132RFLELATree0158.checked
  · decide
  · exact Raw132RFLELATree0151.checked
  · exact Raw132RFLELATree0155.checked
  · exact Raw132RFLELATree0159.checked
  · exact Raw132RFLELATree0164.checked
  · exact Raw132RFLELATree0152.checked
  · exact Raw132RFLELATree0156.checked
  · exact Raw132RFLELATree0160.checked
  · exact Raw132RFLELATree0165.checked
  · decide
  · decide
  · exact Raw132RFLELATree0161.checked
  · decide
  · exact Raw132RFLELATree0153.checked
  · decide
  · exact Raw132RFLELATree0162.checked
  · exact Raw132RFLELATree0166.checked
end Raw132RFLELATree0148
end BB6.Agent20Raw132RFLELA
