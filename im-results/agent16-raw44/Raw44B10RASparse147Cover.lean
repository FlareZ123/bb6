import Raw44B10RASparse147
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RASparse147
open BB6Coverage BB6.Agent13BlankDelay

abbrev table : PartialMachine := BB6.Agent47SparseNGram.Raw44B10RASparse147.table

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent47SparseNGram.Raw44B10RASparse147.never m hm

theorem cover (B : Nat) : Cover (WeightedBound B) table := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms never
#print axioms cover
end BB6.Agent16Raw44B10RASparse147
