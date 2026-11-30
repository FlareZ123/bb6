import Raw11Q0ConditionalAfter116
import Agent5Q0Coarse148

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent39Raw11Q0After116_148
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent39Raw11Q0ConditionalAfter116

theorem parent_matches_source : q0148 = BB6.Agent5Q0Coarse148.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem accepted_parent : Cover (WeightedBound 6164) q0148 := by
  rw [parent_matches_source]
  exact BB6.Agent5Q0Coarse148.cover

theorem cover_from_remaining (B : Nat) (hB : 6164 ≤ B)
    (hRem : ∀ p ∈ rem148, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  cover_from_115_q0148 B hB accepted_parent hRem

#print axioms parent_matches_source
#print axioms accepted_parent
#print axioms cover_from_remaining
end BB6.Agent39Raw11Q0After116_148
