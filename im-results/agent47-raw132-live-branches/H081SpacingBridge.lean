import H081SpacingPatterns
import H081First201Bridge

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump Agent50Zipper

/-- Excluding SpacingThreat on the authentic orbit implies nonhalting of
    every compatible completion of H081 literal 2. -/
theorem never_of_avoidSpacingThreat (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → SmallInvariant s → First201Clean s → SpacingClean s →
      wholeStep s=some (t,s') → I s')
    (ha : ∀ s, I s → SmallInvariant s → First201Clean s → SpacingClean s → ¬ SpacingThreat s)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_avoid11101 (fun s => I s ∧ SpacingClean s) ⟨hi,spacing_clean_initial⟩ _ _ m hm
  · intro s s' t hs hsmall h201 he
    exact ⟨hc s s' t hs.1 hsmall h201 hs.2 he,
      spacing_clean_step hs.2 hsmall.1 hsmall.2.2.1.1 h201 (ha s hs.1 hsmall h201 hs.2) he⟩
  · intro s hs _ _
    exact short_no11101 hs.2.short

/-- The final guard may be proved solely on reset sections, since every
    transition into a spacing failure has the exact reset predecessor. -/
theorem never_of_avoidResetSpacingThreat (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → SmallInvariant s → First201Clean s → SpacingClean s →
      wholeStep s=some (t,s') → I s')
    (ha : ∀ s, I s → SmallInvariant s → First201Clean s → SpacingClean s → ¬ ResetSpacingThreat s)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_avoidSpacingThreat (fun s => I s ∧ ¬ SpacingThreat s) ⟨hi,spacingThreat_initial⟩ _ _ m hm
  · intro s s' t hs hsmall h201 hclean he
    exact ⟨hc s s' t hs.1 hsmall h201 hclean he,
      fun hb => ha s hs.1 hsmall h201 hclean (spacingThreat_predecessor he hb)⟩
  · intro s hs _ _ _
    exact hs.2

/-- Direct six-pattern interface under the established SmallInvariant.
    This is the same final obligation, expressed without AfterTwo. -/
theorem never_of_avoidSpacingPatterns (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → SmallInvariant s → First201Clean s → SpacingClean s →
      wholeStep s=some (t,s') → I s')
    (ha : ∀ s, I s → SmallInvariant s → First201Clean s → SpacingClean s →
      s.gap=1 → ¬ SpacingPatterns s.left)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_avoidSpacingThreat I hi hc _ m hm
  intro s hs hsmall h201 hclean ht
  have h02 := no02_tail hsmall.2.2.1.2
  have h02' := no02_tail h02
  have h02'' := no02_tail h02'
  exact ha s hs hsmall h201 hclean ht.1
    (spacingThreat_patterns h201.1 hsmall.2.2.1.1
      (no02_front h02) (no02_front h02') (no02_front h02'') ht)

#print axioms never_of_avoidSpacingPatterns
#print axioms never_of_avoidResetSpacingThreat
#print axioms spacing_clean_step
#print axioms never_of_avoidSpacingThreat
end BB6Coverage.Agent47H081
