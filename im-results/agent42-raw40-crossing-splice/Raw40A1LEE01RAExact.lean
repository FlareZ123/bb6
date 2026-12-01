import Raw40A1LEE01RAAll
import Raw40A1LEE01RA323
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40A1LEE01RA
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent42Raw40A1LEE01RA323
theorem child_witness_compatible : compatible p witness := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> first
    | have h : p (_,_) = none := by decide; rw [h] at ht; contradiction
    | cases ht <;> rfl
theorem exact_weighted : (∀ m, compatible p m → WeightedBound 1402507 m) ∧
    ∀ B < 1402507, ∃ m, compatible p m ∧ ¬ WeightedBound B m := by
  refine ⟨all, ?_⟩
  intro B hB
  refine ⟨witness,child_witness_compatible,?_⟩
  intro hb
  have h := hb 1402506 0 witness_halts witness_delay
  omega
#print axioms exact_weighted
#print axioms all_quotient
end BB6.Agent19Raw40.Raw40A1LEE01RA
