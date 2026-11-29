import Raw45LBSwapNever
import Raw45D2LBGrowthU
namespace BB6.Agent24Raw45D2LBGrowthUSwap
open BB6Coverage BB6.Agent24Raw45SwapWeighted BB6.Agent24Raw45LBSwapNever
def table : PartialMachine := swapPartial BB6.Agent24Raw45D2LBGrowthU.table
theorem never : ∀ m, compatible table m → NeverHalts m :=
  swapNever BB6.Agent24Raw45D2LBGrowthU.never
#print axioms never
end BB6.Agent24Raw45D2LBGrowthUSwap
