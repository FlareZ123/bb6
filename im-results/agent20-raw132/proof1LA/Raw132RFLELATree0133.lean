import PackedCut
import Raw132RFLELATree0134
import Raw132RFLELATree0135
import Raw132RFLELATree0136
import Raw132RFLELATree0137
import Raw132RFLELATree0138
import Raw132RFLELATree0139
import Raw132RFLELATree0140
import Raw132RFLELATree0141
import Raw132RFLELATree0142
import Raw132RFLELATree0143
import Raw132RFLELATree0144
import Raw132RFLELATree0145
import Raw132RFLELATree0146
import Raw132RFLELATree0147
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0133
def tree : Cut := .split 17 (0,true) (byCutMove [
Raw132RFLELATree0134.tree,
.closed (.cycle 21 3 false (-1)),
Raw132RFLELATree0135.tree,
Raw132RFLELATree0136.tree,
Raw132RFLELATree0137.tree,
.closed (.cycle 18 3 false (0)),
.closed (.cycle 0 22 true (0)),
Raw132RFLELATree0138.tree,
Raw132RFLELATree0139.tree,
Raw132RFLELATree0140.tree,
Raw132RFLELATree0141.tree,
.closed (.cycle 23 3 false (1)),
.closed (.cycle 20 3 false (0)),
.closed (.cycle 21 3 false (-1)),
Raw132RFLELATree0142.tree,
Raw132RFLELATree0143.tree,
Raw132RFLELATree0144.tree,
.closed (.cycle 18 3 false (0)),
.closed (.cycle 0 22 true (0)),
.closed (.cycle 21 3 false (1)),
Raw132RFLELATree0145.tree,
Raw132RFLELATree0146.tree,
Raw132RFLELATree0147.tree,
.closed (.cycle 16 2 false (2))])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 22, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 22, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 17 = some (⟨⟨0,3,15⟩,(1)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0134.checked
  · decide
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0138.checked
  · decide
  · decide
  · exact Raw132RFLELATree0135.checked
  · exact Raw132RFLELATree0139.checked
  · exact Raw132RFLELATree0142.checked
  · exact Raw132RFLELATree0145.checked
  · exact Raw132RFLELATree0136.checked
  · exact Raw132RFLELATree0140.checked
  · exact Raw132RFLELATree0143.checked
  · exact Raw132RFLELATree0146.checked
  · exact Raw132RFLELATree0137.checked
  · exact Raw132RFLELATree0141.checked
  · exact Raw132RFLELATree0144.checked
  · exact Raw132RFLELATree0147.checked
  · decide
  · decide
  · decide
  · decide
end Raw132RFLELATree0133
end BB6.Agent20Raw132RFLELA
