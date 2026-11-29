import Raw44Top
import Raw44B10RAClosedAssembled

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RAChildCover
open BB6Coverage BB6.Agent13BlankDelay

abbrev parent : PartialMachine :=
  BB6.Agent16Raw44Top.child (some ⟨false,true,0⟩)

theorem exact_table : parent = BB6.Agent16Raw44B10RAClosed.parent := by
  funext x
  rcases x with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel

theorem exact_bound : BB6.Agent16Raw44B10RAClosed.bound = 1428 := by decide

theorem cover : Cover (WeightedBound 1428) parent := by
  rw [exact_table, ← exact_bound]
  exact BB6.Agent16Raw44B10RAClosed.cover

#check cover
#print axioms exact_table
#print axioms exact_bound
#print axioms cover
end BB6.Agent16Raw44B10RAChildCover
