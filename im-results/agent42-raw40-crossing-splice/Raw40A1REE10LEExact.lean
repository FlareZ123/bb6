import Raw40A1REE10LEAll
import Raw40E1LastWitness
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40A1REE10LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1ThirtyNineCount
theorem exact_table : lastChild = p :=
  BB6.Agent42Raw40E1EighteenCount.equalTable_sound _ _ (by decide)
theorem exact_weighted : (∀ m, compatible p m → WeightedBound 6052 m) ∧
    ∀ B < 6052, ∃ m, compatible p m ∧ ¬ WeightedBound B m := by
  refine ⟨all, ?_⟩
  intro B hB
  obtain ⟨m,hm,hn⟩ := BB6.Agent42Raw40E1LastWitness.lower B hB
  exact ⟨m,exact_table ▸ hm,hn⟩
#print axioms exact_weighted
#print axioms all_quotient
end BB6.Agent19Raw40.Raw40A1REE10LE
