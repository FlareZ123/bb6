import Lean

namespace BB6.Agent19FrontierPrune
variable {P M A : Type}

def prune (eqb : P → P → Bool) (closed : List P)
    (frontier : List (A × P)) : List (A × P) :=
  frontier.filter fun e => !(closed.any (eqb e.2))

/-- Consume a finite bank of closed cylinders, retaining every other residual. -/
theorem sound (eqb : P → P → Bool)
    (eq_sound : ∀ p q, eqb p q = true → p = q)
    (closed : List P) (Compat : P → M → Prop) (Bound : M → Prop)
    (hclosed : ∀ p ∈ closed, ∀ m, Compat p m → Bound m)
    (frontier : List (A × P)) (m : M)
    (h : Bound m ∨ ∃ e ∈ frontier, Compat e.2 m) :
    Bound m ∨ ∃ e ∈ prune eqb closed frontier, Compat e.2 m := by
  rcases h with hb | ⟨e, he, hq⟩
  · exact Or.inl hb
  · by_cases hh : closed.any (eqb e.2) = true
    · obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp hh
      exact Or.inl (hclosed p hp m (eq_sound e.2 p heq ▸ hq))
    · exact Or.inr ⟨e, by simp [prune, he, hh], hq⟩

/-- Concatenating closed banks agrees with successive removal. -/
theorem prune_append (eqb : P → P → Bool) (xs ys : List P)
    (frontier : List (A × P)) :
    prune eqb (xs ++ ys) frontier = prune eqb ys (prune eqb xs frontier) := by
  simp [prune, List.filter_filter, Bool.not_or, Bool.and_comm]

#print axioms sound
#print axioms prune_append
end BB6.Agent19FrontierPrune
