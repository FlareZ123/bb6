import Raw40A1LCBase
import Raw40C1LC0LCAll
import Raw40C1LC0LEAll
import Raw40C1LC0RCAll
import Raw40C1LC0RDAll
import Raw40C1LC0REAll
import Raw40C1LC1LBAll
import Raw40C1LC1LCAll
import Raw40C1LC1RAAll
import Raw40C1LC1LEAll
import Raw40C1LC1RBAll
import Raw40C1LC1RCAll
import Raw40C1LC1RDAll
import Raw40C1LC1REAll
import Raw40A1LC1REExact
import Raw40A1LC1RAExact
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.A1LC
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier

theorem children : ∀ e ∈ bounds, ∀ m, TNFQuotientCompatible (child e.1) m → WeightedBound e.2 m := by
  intro e he
  simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro m hm
    have eq : child ⟨false,false,2⟩ = Raw40C1LC0LC.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC0LC.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨false,false,4⟩ = Raw40C1LC0LE.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC0LE.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨false,true,2⟩ = Raw40C1LC0RC.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC0RC.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨false,true,3⟩ = Raw40C1LC0RD.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC0RD.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨false,true,4⟩ = Raw40C1LC0RE.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC0RE.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,false,1⟩ = Raw40C1LC1LB.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1LB.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,false,2⟩ = Raw40C1LC1LC.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1LC.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,false,4⟩ = Raw40C1LC1LE.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1LE.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,true,0⟩ = Raw40C1LC1RA.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1RA.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,true,1⟩ = Raw40C1LC1RB.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1RB.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,true,2⟩ = Raw40C1LC1RC.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1RC.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,true,3⟩ = Raw40C1LC1RD.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1RD.all_quotient m (eq ▸ hm)
  · intro m hm
    have eq : child ⟨true,true,4⟩ = Raw40C1LC1RE.p := equalTable_sound _ _ (by decide)
    exact Raw40C1LC1RE.all_quotient m (eq ▸ hm)

theorem all_quotient : ∀ m, TNFQuotientCompatible p m → WeightedBound 7863 m := close children

theorem all : ∀ m, compatible p m → WeightedBound 7863 m := by
  intro m hm
  exact all_quotient m (compatible_quotient hm)

theorem witness_compatible : compatible p Raw40C1LC1RE.witness := by
  intro s t ht
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> first
    | have h : p (_,_) = none := by decide; rw [h] at ht; contradiction
    | cases ht <;> rfl

theorem exact_weighted : (∀ m, compatible p m → WeightedBound 7863 m) ∧
    ∀ B < 7863, ∃ m, compatible p m ∧ ¬ WeightedBound B m := by
  refine ⟨all, ?_⟩
  intro B hB
  refine ⟨Raw40C1LC1RE.witness, witness_compatible, ?_⟩
  intro hb
  have h := hb 7862 0 Raw40C1LC1RE.witness_halts Raw40C1LC1RE.witness_delay
  omega

#print axioms children
#print axioms all_quotient
#print axioms exact_weighted
end BB6.Agent19Raw40.A1LC
