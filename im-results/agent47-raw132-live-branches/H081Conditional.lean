import H081Small

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump Agent50Zipper

/-- Transfer arbitrarily long successful reduced prefixes to every concrete
    completion of the original H081 partial table. -/
theorem never_of_long_prefixes
    (h : ∀ k, ∃ t z, k≤t ∧ run0 p t ⟨0,[],[]⟩=some z)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,z,ht,hr⟩ := h n
  have hz : (zrun p t start).map project = some z := (run_project p t start).trans hr
  cases he : zrun p t start with
  | none => simp [he] at hz
  | some z' =>
    have H := zrun_sound p m hm t start z' he
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases hh : run m n blank with
    | none => simp [hh] at H
    | some c => rfl

/-- The single remaining reachability condition for all 25 completions:
    exclude the reset prefix 2,0,1 using a closed auxiliary invariant. -/
theorem never_of_avoid201 (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → SmallInvariant s → wholeStep s=some (t,s') → I s')
    (ha : ∀ s, I s → SmallInvariant s → s.gap=0 ∨ s.gap=3 → Avoid201 s)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_long_prefixes _ m hm
  intro k
  obtain ⟨t,ht,s,hs,z,hz,he⟩ := unbounded_avoid201 I hi hc ha k
  exact ⟨t,z,ht,hz⟩

/-- Alternative sufficient criterion allowing gaps through four. -/
theorem never_of_four (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → extendedStep s=some (t,s') → I s')
    (hb : ∀ s, I s → s.gap=0 ∨ s.gap=3 ∨ s.gap=4 → ResetBound s)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_long_prefixes _ m hm
  intro k
  obtain ⟨t,ht,s,hs,hr,hg,z,hz,he⟩ := unbounded_four I hi hc hb k
  exact ⟨t,z,ht,hz⟩

#print axioms never_of_avoid201
#print axioms never_of_four
end BB6Coverage.Agent47H081
