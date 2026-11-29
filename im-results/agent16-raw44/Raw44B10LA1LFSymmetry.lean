import Raw44B10LAEFSymmetry
import Raw44B10LAC11LEClosedAssembled
namespace BB6.Agent16Raw44B10LA1LFSymmetry
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent16Raw44B10LAEFSymmetry
theorem cover_1LF : Cover (WeightedBound 4138) (parentF true false) := by
  apply transfer
  have h : parentE true false = BB6.Agent16Raw44B10LAC11LEClosed.parent := by rfl
  rw [h]
  exact BB6.Agent16Raw44B10LAC11LEClosed.cover
#print axioms cover_1LF
end BB6.Agent16Raw44B10LA1LFSymmetry
