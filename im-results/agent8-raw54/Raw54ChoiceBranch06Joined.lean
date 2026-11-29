import Raw54ChoiceBranch06
import Raw54ResidualLedger
import Raw54SortedSubset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.ChoiceBranch06Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedSubset
open BB6.Agent8Raw54.ChoiceBranches BB6.Agent8Raw54.ResidualLedger
theorem subset : includedSorted Raw54ChoiceBranch06.keys ResidualLedger.keys = true := by decide +kernel
theorem cover : Cover (WeightedBound 100000) Raw54ChoiceBranch06.p :=
  Raw54ChoiceBranch06.coverWith (by decide) (checkedSortedSubset subset ResidualLedger.covered)
#print axioms subset
#print axioms cover
end BB6.Agent8Raw54.ChoiceBranch06Closed
