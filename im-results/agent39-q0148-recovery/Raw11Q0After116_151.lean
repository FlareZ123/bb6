import Raw11Q0ConditionalAfter116
import Agent5Q0Coarse151

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent39Raw11Q0After116_151
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent39Raw11Q0ConditionalAfter116

theorem parent_matches_source : q0151 = BB6.Agent5Q0Coarse151.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem accepted_parent : Cover (WeightedBound 59642) q0151 := by
  rw [parent_matches_source]
  exact BB6.Agent5Q0Coarse151.cover

theorem cover_from_remaining (B : Nat) (hB : 59642 ≤ B)
    (hRem : ∀ p ∈ rem151, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  cover_from_115_q0151 B hB accepted_parent hRem

#print axioms parent_matches_source
#print axioms accepted_parent
#print axioms cover_from_remaining
end BB6.Agent39Raw11Q0After116_151
