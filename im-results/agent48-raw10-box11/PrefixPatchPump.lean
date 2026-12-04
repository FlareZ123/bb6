import PrefixPatch
namespace BB6.PrefixPatch

/-- Closed stacks cannot grow, but open stacks may acquire an arbitrary
finite prefix without invalidating the tail guard. -/
theorem StackPatch.allows_append {p : StackPatch α} {l r : List α}
    (hl : p.Allows l) (hr : p.Allows r) : p.Allows (l++r) := by
  intro hc
  rw [hl hc,hr hc]
  rfl

/-- A valid positive-cost patch whose output cylinders are contained in
its input cylinders is an all-time escape certificate. The output may
grow both tapes, or only one (as in translated traveling waves). -/
theorem Patch.pump {path : Nat → Config μ α → Config μ α → Prop}
    (trans : ∀ {a b s t v}, path a s t → path b t v → path (a+b) s v)
    (refl : ∀ s, path 0 s s)
    {p : Patch μ α} (hp : p.Valid path)
    (hm : p.dst = p.src) (hc : 0 < p.cost)
    {dl du : List α}
    (hl : p.left.output = p.left.input++dl)
    (hu : p.right.output = p.right.input++du)
    (hal : p.left.Allows dl) (hau : p.right.Allows du)
    (l u : List α) (al : p.left.Allows l) (au : p.right.Allows u)
    (n : Nat) :
    ∃ t l' u', n ≤ t ∧ p.left.Allows l' ∧ p.right.Allows u' ∧
      path t ⟨p.src,p.left.input++l,p.right.input++u⟩
        ⟨p.src,p.left.input++l',p.right.input++u'⟩ := by
  induction n with
  | zero => exact ⟨0,l,u,Nat.le_refl _,al,au,refl _⟩
  | succ n ih =>
    obtain ⟨t,l',u',ht,al',au',hr⟩ := ih
    have h := hp l' u' al' au'
    rw [hm,hl,hu] at h
    simp only [List.append_assoc] at h
    exact ⟨t+p.cost,dl++l',du++u',by omega,
      StackPatch.allows_append hal al',StackPatch.allows_append hau au',
      trans hr h⟩

#print axioms Patch.pump
end BB6.PrefixPatch
