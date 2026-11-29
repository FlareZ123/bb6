import Raw40E0SeventeenLF
import Raw40TenFamilyCount

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent42Raw40TenFamilyE0SeventeenLFCount
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

def remaining : List (List Move × PartialMachine) :=
  BB6.Agent19Raw40.E0SeventeenLF.prune BB6.Agent42Raw40TenFamilyCount.remaining

theorem count : remaining.length = 57 := by decide

theorem prune_sound_and_count (B : Nat) (hB : 20938 ≤ B) (m : Machine)
    (h : WeightedBound B m ∨
      ∃ e ∈ BB6.Agent42Raw40TenFamilyCount.remaining,
        TNFQuotientCompatible e.2 m) :
    (WeightedBound B m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m) ∧
      remaining.length = 57 := by
  exact ⟨BB6.Agent19Raw40.E0SeventeenLF.prune_sound B hB
    BB6.Agent42Raw40TenFamilyCount.remaining m h, count⟩

/-- Joint exact 0LF child theorem, sharp 17-child Cover bound, and
    conditional 74-to-57 frontier refinement. -/
theorem source_accepted :
    BB6.Agent19Raw40.Raw40A0LEE00LF.exact_weighted ∧
    (∀ B < 20938, ∃ p ∈ BB6.Agent19Raw40.E0SeventeenLF.closed, ∃ m,
      compatible p m ∧ ¬ WeightedBound B m) ∧
    (∀ B, 20938 ≤ B → ∀ m,
      WeightedBound B m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m) ∧
    remaining.length = 57 := by
  refine ⟨BB6.Agent19Raw40.Raw40A0LEE00LF.exact_weighted,
    BB6.Agent19Raw40.E0SeventeenLF.sharp, ?_, count⟩
  intro B hB m h
  exact (prune_sound_and_count B hB m h).1

#print axioms prune_sound_and_count
#print axioms source_accepted

theorem source_accepted_v2 := source_accepted
#print axioms source_accepted_v2
end BB6.Agent42Raw40TenFamilyE0SeventeenLFCount
