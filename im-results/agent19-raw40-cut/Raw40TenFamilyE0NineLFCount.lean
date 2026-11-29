import Raw40E0NineLF
import Raw40TenFamilyE0EightCount

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent42Raw40TenFamilyE0NineLFCount
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- Exact residual frontier after applying the 0LF child to E0Eight's 66. -/
def remaining : List (List Move × PartialMachine) :=
  BB6.Agent19Raw40.E0NineLF.prune BB6.Agent42Raw40TenFamilyE0EightCount.remaining

theorem residual_count : remaining.length = 65 := by decide

theorem prune_sound_and_count (B : Nat) (hB : 9475 ≤ B) (m : Machine)
    (h : WeightedBound B m ∨
      ∃ e ∈ BB6.Agent42Raw40TenFamilyE0EightCount.remaining,
        TNFQuotientCompatible e.2 m) :
    (WeightedBound B m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m) ∧
      remaining.length = 65 := by
  exact ⟨BB6.Agent19Raw40.E0NineLF.prune_sound B hB
    BB6.Agent42Raw40TenFamilyE0EightCount.remaining m h, count⟩

/-- Joint exact child maximum and conditional nine-child frontier reduction. -/
theorem exact_weighted_count :
    BB6.Agent19Raw40.Raw40A0LEE00LF.exact_weighted ∧
    (∀ B, 9475 ≤ B → ∀ m,
      WeightedBound B m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m) ∧
    remaining.length = 65 := by
  refine ⟨BB6.Agent19Raw40.Raw40A0LEE00LF.exact_weighted, ?_, residual_count⟩
  intro B hB m h
  exact (prune_sound_and_count B hB m h).1

#print axioms prune_sound_and_count
#print axioms exact_weighted_count

/-- The audited count theorem packages the exact child result and the
    conditional residual-cover preservation, not just a numeral. -/
theorem count := exact_weighted_count
#print axioms count
end BB6.Agent42Raw40TenFamilyE0NineLFCount
