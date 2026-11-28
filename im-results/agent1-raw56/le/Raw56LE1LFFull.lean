import Raw56LE1LFPartialAll
import Raw56LE17557Source

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.LE1LFFull
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent1Raw56.LE1LFPartial

abbrev leaf := BB6.Agent1Raw56.LE17557Base.p

theorem residual_head_eq : remaining1.head!.2 = leaf := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

theorem remaining_singleton : remaining1 = [remaining1.head!] := by
  cases h : remaining1 with
  | nil =>
    have hc := count1
    rw [h] at hc
    simp at hc
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      have hc := count1
      rw [h] at hc
      simp at hc

theorem leaf_quotient_bound (m : Machine)
    (hq : TNFQuotientCompatible leaf m) : WeightedBound 7014 m := by
  apply quotientSafe (p:=leaf) (B:=7014) (by decide) ?_ m hq
  intro m' hm'
  exact weighted_never 7014 m' (BB6.Agent11Raw56.LE17557Source.never m' hm')

theorem all_quotient (m : Machine)
    (hq : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  rcases sound1 m hq with hb | ⟨e,he,heq⟩
  · exact hb
  · rw [remaining_singleton] at he
    simp at he
    subst e
    rw [residual_head_eq] at heq
    exact leaf_quotient_bound m heq

theorem cover : Cover (WeightedBound 7014) p := by
  refine .leaf p ?_
  intro m hm
  exact all_quotient m (compatible_quotient hm)

#print axioms residual_head_eq
#print axioms leaf_quotient_bound
#print axioms all_quotient
#print axioms cover
end BB6.Agent11Raw56.LE1LFFull
