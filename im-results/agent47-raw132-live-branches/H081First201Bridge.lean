import H081First201
import H081Conditional

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump Agent50Zipper

/-- It is now sufficient to exclude 11101 at the reset sections, not 201
    anywhere independently. The language theorem discharges all other
    first-201 predecessors and all other section-safety conditions. -/
theorem never_of_avoid11101 (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → SmallInvariant s → First201Clean s →
      wholeStep s=some (t,s') → I s')
    (ha : ∀ s, I s → SmallInvariant s → First201Clean s → ¬ Reset11101 s)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_avoid201 (fun s => I s ∧ First201Clean s) ⟨hi,first201_initial⟩ _ _ m hm
  · intro s s' t hs hsmall he
    exact ⟨hc s s' t hs.1 hsmall hs.2 he,
      first201_step hs.2 hsmall.1 (ha s hs.1 hsmall hs.2) he⟩
  · intro s hs _ _
    exact (avoid201_iff s).mpr (first201_no_prefix hs.2)

#print axioms never_of_avoid11101
end BB6Coverage.Agent47H081
