import Raw0CanonicalE0
import F344F1Complete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50Raw0CanonicalBoth
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot
open BB6.Agent34F344Canonical (p0 B)

def cut : Cut :=
  BB6.Agent50Raw0CanonicalE0.closedF1Cut BB6.Agent50F344F1.Complete.f1_complete

theorem checked : check B p0 2 cut = true :=
  BB6.Agent50Raw0CanonicalE0.closed_checked BB6.Agent50F344F1.Complete.f1_complete

theorem count : (residuals p0 2 cut).length = 31 :=
  BB6.Agent50Raw0CanonicalE0.closed_count BB6.Agent50F344F1.Complete.f1_complete

theorem sound : ∀ m, compatible p0 m →
    WeightedBound B m ∨
      ∃ e ∈ residuals p0 2 cut, TNFQuotientCompatible e.2 m :=
  BB6.Agent50Raw0CanonicalE0.closed_sound BB6.Agent50F344F1.Complete.f1_complete

#print axioms checked
#print axioms count
#print axioms sound
end BB6.Agent50Raw0CanonicalBoth
