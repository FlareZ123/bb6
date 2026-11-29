import PackedCut
import Raw132RFLELATree0051
import Raw132RFLELATree0052
import Raw132RFLELATree0053
import Raw132RFLELATree0054
import Raw132RFLELATree0055
import Raw132RFLELATree0056
import Raw132RFLELATree0057
import Raw132RFLELATree0058
import Raw132RFLELATree0059
import Raw132RFLELATree0060
import Raw132RFLELATree0061
import Raw132RFLELATree0062
import Raw132RFLELATree0063
import Raw132RFLELATree0064
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
namespace Raw132RFLELATree0050
def tree : Cut := .split 10 (0,true) (byCutMove [
Raw132RFLELATree0051.tree,
Raw132RFLELATree0052.tree,
Raw132RFLELATree0053.tree,
.closed (.cycle 7 6 false (5)),
Raw132RFLELATree0054.tree,
.closed (.cycle 18 6 false (0)),
.closed (.cycle 0 12 true (0)),
.closed (.cycle 8 4 true (4)),
Raw132RFLELATree0055.tree,
Raw132RFLELATree0056.tree,
Raw132RFLELATree0057.tree,
.closed (.cycle 7 4 false (5)),
.closed (.cycle 18 3 false (0)),
Raw132RFLELATree0058.tree,
Raw132RFLELATree0059.tree,
Raw132RFLELATree0060.tree,
Raw132RFLELATree0061.tree,
.closed (.cycle 18 6 false (0)),
.closed (.cycle 0 12 true (0)),
.closed (.cycle 9 2 false (5)),
Raw132RFLELATree0062.tree,
Raw132RFLELATree0063.tree,
Raw132RFLELATree0064.tree,
.closed (.cycle 10 2 true (4))])
theorem checked : BB6.Agent32PackedCut.checkAt 3000 [7, 24, 11, 2, 13, 24, 17, 24, 21, 24, 18, 2] 6 9 (⟨⟨1,51,0⟩,(5)⟩ : H) tree = true := by
  unfold tree
  rw [BB6.Agent32PackedCut.checkAt]
  rw [show advanceH (FAR.fromCodes [7, 24, 11, 2, 13, 24, 17, 24, 21, 24, 18, 2]) 9 (⟨⟨1,51,0⟩,(5)⟩ : H) 10 = some (⟨⟨0,25,1⟩,(4)⟩ : H) from by decide]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩
  intro mv
  rcases mv with ⟨w,r,q⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
  · exact Raw132RFLELATree0051.checked
  · decide
  · decide
  · decide
  · exact Raw132RFLELATree0052.checked
  · decide
  · exact Raw132RFLELATree0058.checked
  · decide
  · exact Raw132RFLELATree0053.checked
  · exact Raw132RFLELATree0055.checked
  · exact Raw132RFLELATree0059.checked
  · exact Raw132RFLELATree0062.checked
  · decide
  · exact Raw132RFLELATree0056.checked
  · exact Raw132RFLELATree0060.checked
  · exact Raw132RFLELATree0063.checked
  · exact Raw132RFLELATree0054.checked
  · exact Raw132RFLELATree0057.checked
  · exact Raw132RFLELATree0061.checked
  · exact Raw132RFLELATree0064.checked
  · decide
  · decide
  · decide
  · decide
end Raw132RFLELATree0050
end BB6.Agent20Raw132RFLELA
