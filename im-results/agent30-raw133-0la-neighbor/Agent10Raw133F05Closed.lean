import Agent10Raw133F05
import F05SharedRegularProof
import F05NineBitCounterProof
import F05NonzeroCarryProof
import F05IndependentCountersProof
import F05CoupledBudgetProof

namespace BB6.Agent10Raw133F05
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
set_option maxHeartbeats 0

/-- All six residual exact partial tables in the conditional F05 parent
have unconditional Covers at every bound. -/
theorem remaining_closed : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [remainingTables, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with h|h|h|h|h|h
  · subst t
    exact BB6.Agent10F05SharedRegular.p0_cover _
  · subst t
    exact BB6.Agent10F05SharedRegular.p1_cover _
  · subst t
    exact BB6.Agent10F05NineBit.p14_cover _
  · subst t
    exact BB6.Agent10F05NonzeroCarry.p15_cover _
  · subst t
    exact BB6.Agent10F05IndependentCounters.p18_cover _
  · subst t
    exact BB6.Agent10F05CoupledBudget.p22_cover _

theorem cover : Cover (WeightedBound 1000000) parent :=
  cover_of_remaining remaining_closed
#print axioms remaining_closed
#print axioms cover
end BB6.Agent10Raw133F05
