import Raw40E0Seven
import Raw40TenFamilyCount

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent42Raw40TenFamilyE0Count
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- Five E0 child tables removed from the exact 74-entry ten-family
    candidate list. This is a roster count, not a parent Cover. -/
def remaining : List (List Move × PartialMachine) :=
  BB6.Agent19Raw40.E0Five.prune BB6.Agent42Raw40TenFamilyCount.remaining

theorem remaining_count : remaining.length = 69 := by decide

/-- The five-child filter preserves the generic frontier disjunction;
    parent soundness still depends on the ten-family Cover theorem. -/
theorem prune_sound_and_count (B : Nat) (hB : 9475 ≤ B) (m : Machine)
    (h : WeightedBound B m ∨
      ∃ e ∈ BB6.Agent42Raw40TenFamilyCount.remaining,
        TNFQuotientCompatible e.2 m) :
    (WeightedBound B m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m) ∧
      remaining.length = 69 := by
  exact ⟨BB6.Agent19Raw40.E0Five.prune_sound B hB
    BB6.Agent42Raw40TenFamilyCount.remaining m h, remaining_count⟩

#print axioms remaining_count
#print axioms prune_sound_and_count

/-- Include the source-audited 0LE/1RB child. -/
def remainingSix : List (List Move × PartialMachine) :=
  BB6.Agent19Raw40.E0Six.prune BB6.Agent42Raw40TenFamilyCount.remaining

theorem remaining_six_count : remainingSix.length = 68 := by decide

theorem prune_sound_and_count_six (B : Nat) (hB : 9475 ≤ B) (m : Machine)
    (h : WeightedBound B m ∨
      ∃ e ∈ BB6.Agent42Raw40TenFamilyCount.remaining,
        TNFQuotientCompatible e.2 m) :
    (WeightedBound B m ∨
      ∃ e ∈ remainingSix, TNFQuotientCompatible e.2 m) ∧
      remainingSix.length = 68 := by
  exact ⟨BB6.Agent19Raw40.E0Six.prune_sound B hB
    BB6.Agent42Raw40TenFamilyCount.remaining m h, remaining_six_count⟩

#print axioms remaining_six_count
#print axioms prune_sound_and_count_six

/-- Include the source-audited 0LE/0RB child as the seventh E0 cylinder. -/
def remainingSeven : List (List Move × PartialMachine) :=
  BB6.Agent19Raw40.E0Seven.prune BB6.Agent42Raw40TenFamilyCount.remaining

theorem remaining_seven_count : remainingSeven.length = 67 := by decide

theorem prune_sound_and_count_seven (B : Nat) (hB : 9475 ≤ B) (m : Machine)
    (h : WeightedBound B m ∨
      ∃ e ∈ BB6.Agent42Raw40TenFamilyCount.remaining,
        TNFQuotientCompatible e.2 m) :
    (WeightedBound B m ∨
      ∃ e ∈ remainingSeven, TNFQuotientCompatible e.2 m) ∧
      remainingSeven.length = 67 := by
  exact ⟨BB6.Agent19Raw40.E0Seven.prune_sound B hB
    BB6.Agent42Raw40TenFamilyCount.remaining m h, remaining_seven_count⟩

#print axioms remaining_seven_count
#print axioms prune_sound_and_count_seven
end BB6.Agent42Raw40TenFamilyE0Count
