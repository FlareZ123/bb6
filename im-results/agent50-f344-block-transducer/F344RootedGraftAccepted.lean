import F344Entry
import F344RootedGraft
import F344RootedGraftExtension
import F344OffpathComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent34F344Integration

open BB6Coverage
open BB6.Agent39F344RootedGraft
open BB6.Agent47RootZero
open BB6.Agent50TNFPilot
open BB6.Agent50F344GraftExtension

/-- The blank-start F344 theorem supplies exactly the universal completion
    hypothesis required by Agent 39's authenticated Raw0 rooted graft. -/
theorem f344Never : F344Never :=
  fun m hm => BB6.Agent50F344Finite.f344_never m hm

/-- The improved Raw0 graft closes one four-step lasso and twenty blank-ray children, leaving exactly 179 residual cylinders. -/
theorem raw0F344Residuals_count_f344 :
    (raw0F344ResidualsImproved f344Never).length = 179 :=
  raw0F344ResidualsImproved_count f344Never

/-- Every Raw0 completion is either within the 7014 weighted bound or lies
    in one of the exact residual cylinders after the lasso-refined F344 graft. -/
theorem raw0F344Frontier_sound_f344 :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨
        ∃ e ∈ raw0F344ResidualsImproved f344Never, compatible e.2 m :=
  raw0F344FrontierImproved_sound f344Never

#print axioms f344Never
#print axioms raw0F344Residuals_count_f344
#print axioms raw0F344Frontier_sound_f344

open BB6.Agent50F344OffpathComplete

theorem raw0CompleteResiduals_count_f344 :
    (raw0CompleteResiduals f344Never).length = 118 :=
  raw0CompleteResiduals_count f344Never

theorem raw0CompleteFrontier_sound_f344 :
    ∀ m, compatible raw0 m →
      WeightedBound 7014 m ∨
        ∃ e ∈ raw0CompleteResiduals f344Never, compatible e.2 m :=
  raw0CompleteFrontier_sound f344Never

#print axioms raw0CompleteResiduals_count_f344
#print axioms raw0CompleteFrontier_sound_f344

end BB6.Agent34F344Integration
