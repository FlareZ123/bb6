import Raw54ChoiceBranch00
import Raw54ChoiceBranch12
import Raw54ResidualLedger
import Raw54SortedSubset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.ChoiceEarlyClosed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedSubset
open BB6.Agent8Raw54.ChoiceBranches BB6.Agent8Raw54.ResidualLedger
theorem subset00 : includedSorted Raw54ChoiceBranch00.keys ResidualLedger.keys = true := by decide +kernel
theorem subset12 : includedSorted Raw54ChoiceBranch12.keys ResidualLedger.keys = true := by decide +kernel
theorem cover00 : Cover (WeightedBound 100000) Raw54ChoiceBranch00.p :=
  Raw54ChoiceBranch00.coverWith (by decide) (checkedSortedSubset subset00 ResidualLedger.covered)
theorem cover12 : Cover (WeightedBound 100000) Raw54ChoiceBranch12.p :=
  Raw54ChoiceBranch12.coverWith (by decide) (checkedSortedSubset subset12 ResidualLedger.covered)
#print axioms subset00
#print axioms subset12
#print axioms cover00
#print axioms cover12
end BB6.Agent8Raw54.ChoiceEarlyClosed
