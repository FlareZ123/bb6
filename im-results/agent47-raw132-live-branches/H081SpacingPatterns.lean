import H081SpacingPredecessor

namespace BB6Coverage.Agent47H081

/-- With the established language and small-digit bounds, the final bad
    phase-one spacing state has one of six explicit left prefixes. -/
def SpacingPatterns (L : List Nat) : Prop :=
  let a := L.headD 0
  let b := L.tail.headD 0
  let c := L.tail.tail.headD 0
  let d := L.tail.tail.tail.headD 0
  let e := L.tail.tail.tail.tail.headD 0
  a=1 ∧ (b=2 ∨ (b=1 ∧ c=2) ∨ (b=1 ∧ c=1 ∧ d=2) ∨
    (b=1 ∧ c=1 ∧ d=1 ∧ e=2) ∨ (b=1 ∧ c=0 ∧ d=1 ∧ e=2) ∨
    (b=1 ∧ c=1 ∧ d=1 ∧ e=0))

set_option maxHeartbeats 1000000 in
theorem spacingThreat_patterns {s : Section} (h : LanguageClean s)
    (hl : ∀ x ∈ s.left.tail, x≤2)
    (hbc : s.left.tail.headD 0=0 → s.left.tail.tail.headD 0≤1)
    (hcd : s.left.tail.tail.headD 0=0 → s.left.tail.tail.tail.headD 0≤1)
    (hde : s.left.tail.tail.tail.headD 0=0 → s.left.tail.tail.tail.tail.headD 0≤1)
    (ht : SpacingThreat s) : SpacingPatterns s.left := by
  let L := s.left.tail
  let b := L.headD 0
  let c := L.tail.headD 0
  let d := L.tail.tail.headD 0
  let e := L.tail.tail.tail.headD 0
  have hb := low_head hl
  have hc := low_head (low_tail hl)
  have hd := low_head (low_tail (low_tail hl))
  have he := low_head (low_tail (low_tail (low_tail hl)))
  change b=0 → c≤1 at hbc
  change c=0 → d≤1 at hcd
  change d=0 → e≤1 at hde
  have hbc0 : b=0 → c=0 := by
    intro hb0
    have hnc : c≠1 := fun hc1 => (h.2.2 ht.1).1 ⟨ht.2.1,hb0,hc1⟩
    have := hbc hb0
    omega
  have hbcd : b=0 → c=0 → d=0 := no00_zeros h.1
  have hcde : c=0 → d=0 → e=0 := no00_zeros (no00_tail h.1)
  have hbad := ht.2.2
  change ¬ (b≠2 ∧ c≠2 ∧ d≠2 ∧ e≠2 ∧ ¬ (b=1 ∧ c=1 ∧ d=1 ∧ e=0)) at hbad
  change s.left.headD 0=1 ∧ _
  refine ⟨ht.2.1,?_⟩
  change b=2 ∨ (b=1 ∧ c=2) ∨ (b=1 ∧ c=1 ∧ d=2) ∨ (b=1 ∧ c=1 ∧ d=1 ∧ e=2) ∨ (b=1 ∧ c=0 ∧ d=1 ∧ e=2) ∨ (b=1 ∧ c=1 ∧ d=1 ∧ e=0)
  change b≤2 at hb
  change c≤2 at hc
  change d≤2 at hd
  change e≤2 at he
  by_cases hb0 : b=0
  · have hc0 := hbc0 hb0
    have hd0 := hbcd hb0 hc0
    have he0 := hcde hc0 hd0
    exact False.elim (hbad (by simp [hb0,hc0,hd0,he0]))
  · by_cases hb2 : b=2
    · exact Or.inl hb2
    · have hb1 : b=1 := by omega
      by_cases hc2 : c=2
      · exact Or.inr (Or.inl ⟨hb1,hc2⟩)
      · by_cases hc0 : c=0
        · have hdle := hcd hc0
          by_cases hd0 : d=0
          · have he0 := hcde hc0 hd0
            exact False.elim (hbad (by simp [hb1,hc0,hd0,he0]))
          · have hd1 : d=1 := by omega
            have he2 : e=2 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1,hc0,hd1,he2⟩))))
        · have hc1 : c=1 := by omega
          by_cases hd2 : d=2
          · exact Or.inr (Or.inr (Or.inl ⟨hb1,hc1,hd2⟩))
          · by_cases hd0 : d=0
            · have hele := hde hd0
              exact False.elim (hbad (by omega))
            · have hd1 : d=1 := by omega
              by_cases he2 : e=2
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1,hc1,hd1,he2⟩)))
              · have he0 : e=0 := by omega
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb1,hc1,hd1,he0⟩))))

#print axioms spacingThreat_patterns
end BB6Coverage.Agent47H081
