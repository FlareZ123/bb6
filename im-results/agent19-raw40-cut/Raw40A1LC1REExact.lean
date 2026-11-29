import Raw40A1LC1RELate
import Raw40C1LC1REAll
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.Raw40C1LC1RE
open BB6Coverage BB6.Agent13BlankDelay

/-- Reuse the source-checked late-query witness directly. This avoids comparing
    separately defined machines inside the long HaltsAfter expression. -/
def witness : Machine := A1LC1RELate.Leaf2204.witness

theorem witness_compatible : compatible p witness := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> first
    | have h : p (_,_) = none := by decide; rw [h] at ht; contradiction
    | cases ht <;> rfl

theorem witness_halts : HaltsAfter witness 7862 := by
  exact A1LC1RELate.Leaf2204.witness_halts
theorem witness_delay : 0 ∈ delays (zeroNext witness) 0 := by decide

theorem exact_weighted : (∀ m, compatible p m → WeightedBound 7863 m) ∧
    ∀ B < 7863, ∃ m, compatible p m ∧ ¬ WeightedBound B m := by
  refine ⟨all, ?_⟩
  intro B hB
  refine ⟨witness, witness_compatible, ?_⟩
  intro hb
  have h := hb 7862 0 witness_halts witness_delay
  omega
#print axioms exact_weighted
end BB6.Agent19Raw40.Raw40C1LC1RE
