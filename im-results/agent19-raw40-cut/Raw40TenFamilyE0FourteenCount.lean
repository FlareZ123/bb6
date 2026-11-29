import Raw40E0Fourteen
import Raw40TenFamilyCount

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent42Raw40TenFamilyE0FourteenCount
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

def remaining : List (List Move × PartialMachine) :=
  BB6.Agent19Raw40.E0Fourteen.prune BB6.Agent42Raw40TenFamilyCount.remaining

theorem count : remaining.length = 60 := by decide

theorem prune_sound_and_count (B : Nat) (hB : 20938 ≤ B) (m : Machine)
    (h : WeightedBound B m ∨ ∃ e ∈ BB6.Agent42Raw40TenFamilyCount.remaining,
      TNFQuotientCompatible e.2 m) :
    (WeightedBound B m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m) ∧
      remaining.length = 60 := by
  exact ⟨BB6.Agent19Raw40.E0Fourteen.prune_sound B hB
    BB6.Agent42Raw40TenFamilyCount.remaining m h, count⟩

#print axioms prune_sound_and_count
end BB6.Agent42Raw40TenFamilyE0FourteenCount
