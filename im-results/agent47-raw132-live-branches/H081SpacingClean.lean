import H081SmallOdd

namespace BB6Coverage.Agent47H081

/-- The full collection of new numerical invariants has only one remaining
    external guard: a leading 1 in phase one must have a spaced tail. -/
structure SpacingClean (s : Section) : Prop where
  short : ShortClean s
  right : RightProtected s
  low : LowRight s
  spacing : Spacing2 s
  no01 : NoReset01 s

theorem spacing_clean_initial : SpacingClean initialSection :=
  ⟨short_initial,protected_initial,lowright_initial,spacing_initial,no_reset01_initial⟩

theorem spacing_clean_step {s s' : Section} {t : Nat} (h : SpacingClean s)
    (hr : RightGood s.right) (hl : ∀ x ∈ s.left.tail, x≤2)
    (h201 : First201Clean s) (ht : ¬ SpacingThreat s)
    (he : wholeStep s=some (t,s')) : SpacingClean s' :=
  ⟨short_clean_step h.short h201.1 hr (protected_no_bad h.right) he,
   protected_step h.right h201.1 (top35_no_danger h.low.top35) he,
   lowright_step h.low h.spacing h201 hl h.no01 hr he,
   spacing_step h.spacing ht he,
   no_reset01_step h201 hr he⟩


#print axioms spacing_clean_initial
#print axioms spacing_clean_step
end BB6Coverage.Agent47H081
