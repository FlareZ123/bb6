import Raw11Q0After116_148
import Raw11Q0After116_151
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent39Raw11Q0After116
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent39Raw11Q0ConditionalAfter116
theorem cover_from_remaining (B : Nat) (hB : 59642 ≤ B)
    (hRem : ∀ p ∈ remBoth, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  cover_from_114 B hB
    BB6.Agent39Raw11Q0After116_148.accepted_parent
    BB6.Agent39Raw11Q0After116_151.accepted_parent hRem
#print axioms cover_from_remaining
end BB6.Agent39Raw11Q0After116
