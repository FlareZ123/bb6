import FailureBudgetCantor
import FailureBudgetDecoder

namespace BB6.Agent27FailureBudgetDecoder
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- All even-first-counter prepared states with this minimum survive. -/
def SafeRow (q : Nat) : Prop :=
  ∀ a d, a%2=0 → min a d=q → highLevelNext (.D a d) ≠ none

private theorem onlyZero_two_left {w : Nat} (hc : Cantor w) : OnlyZero (w-2) := by
  cases hc with
  | zero =>
    intro a ha hp
    have h : failureBudgets 0 = [] := by rw [failureBudgets]; simp
    simp [h] at ha
  | @append0 v hv =>
    by_cases hz : v=0
    · subst v
      intro a ha hp
      have h : failureBudgets 0 = [] := by rw [failureBudgets]; simp
      simp [h] at ha
    · rw [show 3*v-2=3*(v-1)+1 by omega]
      have h := (cantor_triple hv).2.1
      intro a ha hp
      rcases (fone (v-1) a).1 ha with hz' | ⟨x,hx,he⟩
      · exact hz'
      · exact False.elim (h x hx (by omega))
  | @append2 v hv =>
    rw [show 3*v+2-2=3*v by omega]
    have h := (cantor_triple (Cantor.append0 hv)).2.2.1
    intro a ha hp
    exact False.elim (h a ha hp)

private theorem cantor_matchBand {w : Nat} (hc : Cantor w) (hw : 2≤w) :
    MatchBand (3*(w+1)) := by
  have he := (cantor_triple hc).1
  have h0 := cantor_triple (Cantor.append0 hc)
  have h2 := cantor_triple (Cantor.append2 hc)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show 3*(w+1)-1=3*w+2 by omega]
    exact h2.2.2.1
  · rw [show 3*(w+1)-2=3*w+1 by omega]
    exact h0.2.2.2
  · rw [show 3*(w+1)-3=3*w by omega]
    exact h0.2.2.1
  · rw [show 3*(w+1)-4=3*w-1 by omega]
    exact h0.2.1
  · rw [show 3*(w+1)-6=3*(w-1) by omega,match_three_iff (w-1) (by omega)]
    rw [show w-1-1=w-2 by omega]
    exact onlyZero_two_left hc

/-- The complete Cantor band, including both 0-ending and 2-ending indices. -/
theorem cantor_four_rows {w : Nat} (hc : Cantor w) (hw : 2≤w) :
    ∀ q, 3*w-3≤q → q≤3*w → SafeRow q := by
  intro q hlo hhi a d ha hm
  let p := 3*(w+1)
  have he := (cantor_triple hc).1
  have hodd : p%2=1 := by dsimp [p]; omega
  have hp : 9≤p := by dsimp [p]; omega
  have h := cantor_matchBand hc hw
  change MatchBand p at h
  have hl : p-6≤q := by dsimp [p]; omega
  have hh : q≤p-3 := by dsimp [p]; omega
  rcases h with ⟨h1,h2,h3,h4,h6⟩
  have hq : q=p-6 ∨ q=p-5 ∨ q=p-4 ∨ q=p-3 := by omega
  rcases hq with h | h | h | h <;> rw [h] at hm
  · apply match_safe_odd (p-6) a d (by omega) ha hm
    · rw [show p-6+3=p-3 by omega]; exact h3
    · exact h6
    · rw [show p-6+2=p-4 by omega]; exact h4
  · apply match_safe_even (p-5) a d (by omega) (by omega) ha hm
    · rw [show p-5+2=p-3 by omega]; exact h3
    · rw [show p-5+1=p-4 by omega]; exact h4
    · rw [show p-5-1=p-6 by omega]; exact h6
  · apply match_safe_odd (p-4) a d (by omega) ha hm
    · rw [show p-4+3=p-1 by omega]; exact h1
    · exact h4
    · rw [show p-4+2=p-2 by omega]; exact h2
  · apply match_safe_even (p-3) a d (by omega) (by omega) ha hm
    · rw [show p-3+2=p-1 by omega]; exact h1
    · rw [show p-3+1=p-2 by omega]; exact h2
    · rw [show p-3-1=p-4 by omega]; exact h4

/-- Every matching fatal budget at q+2 or q+1 yields an actual even-first
    terminal state of minimum q, for positive even q. -/
theorem safe_even_necessary (q : Nat) (hq : 0<q) (he : q%2=0) (hs : SafeRow q) :
    MatchEmpty (q+2) ∧ MatchEmpty (q+1) := by
  constructor
  · intro A hA hpar
    let a := q+2+A
    have ha : a%2=0 := by dsimp [a]; omega
    have hm : min a q=q := Nat.min_eq_right (by dsimp [a]; omega)
    apply hs a q ha hm
    apply (terminalTest_iff a q).1
    have haz : a≠0 := by dsimp [a]; omega
    have hodd : ¬(q%2=1 ∧ a≥q+5) := by omega
    have ha1 : a%2≠1 := by omega
    by_cases hz : A=0
    · have hnear : ¬(q%2=0 ∧ a≥q+3) := by dsimp [a]; omega
      have hd : a=q+2 := by dsimp [a]; omega
      simp only [terminalTest,if_neg haz,if_neg hodd,if_neg hnear,if_neg ha1,if_pos hd,List.contains_iff_mem]
      rwa [hd,←hz]
    · have hfar : q%2=0 ∧ a≥q+3 := by dsimp [a]; omega
      simp only [terminalTest,if_neg haz,if_neg hodd,if_pos hfar,List.contains_iff_mem]
      rw [show a-q-2=A by dsimp [a]; omega]
      exact hA
  · intro A hA hpar
    let d := q+A-1
    have hd : d%2=0 := by dsimp [d]; omega
    have hm : min q d=q := Nat.min_eq_left (by dsimp [d]; omega)
    apply hs q d he hm
    apply (terminalTest_iff q d).1
    have haz : q≠0 := by omega
    have ho : ¬(d%2=1 ∧ q≥d+5) := by omega
    have hl : ¬(d%2=0 ∧ q≥d+3) := by dsimp [d]; omega
    have ha1 : q%2≠1 := by omega
    have hdiag : q≠d+2 := by dsimp [d]; omega
    have hd1 : d%2≠1 := by omega
    simp only [terminalTest,if_neg haz,if_neg ho,if_neg hl,if_neg ha1,if_neg hdiag,if_neg hd1,List.contains_iff_mem]
    rw [show d+1-q=A by dsimp [d]; omega]
    exact hA

/-- Exact classification of all positive even rows divisible by six. -/
theorem safe_row_three_iff (w : Nat) (hw : 2≤w) (he : w%2=0) :
    SafeRow (3*w) ↔ Cantor w := by
  constructor
  · intro hs
    have h := safe_even_necessary (3*w) (by omega) (by omega) hs
    have h0 := ((match_one_iff w).1 h.2).2
    have h1 := ((match_two_iff w).1 h.1).1
    exact ((even_pair_iff_cantor w he).2).1 ⟨h0,h1⟩
  · intro hc
    exact cantor_four_rows hc hw _ (by omega) (by omega)

/-- Exact classification of all positive even rows congruent to four mod six. -/
theorem safe_row_three_minus_two_iff (w : Nat) (hw : 2≤w) (he : w%2=0) :
    SafeRow (3*w-2) ↔ Cantor w := by
  constructor
  · intro hs
    have h := safe_even_necessary (3*w-2) (by omega) (by omega) hs
    have h0 : MatchEmpty (3*w) := by
      rw [show 3*w-2+2=3*w by omega] at h; exact h.1
    have h1 : MatchEmpty (3*w-1) := by
      rw [show 3*w-2+1=3*w-1 by omega] at h; exact h.2
    have hm : MatchEmpty (w-1) := by
      intro a ha hp
      have hh := (match_three_iff w (by omega)).1 h0 a ha hp
      omega
    have hc : MatchEmpty w := by
      rw [show 3*w-1=3*(w-1)+2 by omega,match_two_iff] at h1
      have h := h1.1
      rwa [show w-1+1=w by omega] at h
    exact ((even_pair_iff_cantor w he).1).1 ⟨hm,hc⟩
  · intro hc
    exact cantor_four_rows hc hw _ (by omega) (by omega)

/-- Every row congruent to one or two mod six has a fixed-gap halter. -/
theorem bad_row_mod_six (q : Nat) (h : q%6=1 ∨ q%6=2) : ¬SafeRow q := by
  intro hs
  rcases h with ho | he
  · let a := q+5
    have ha : a%2=0 := by dsimp [a]; omega
    have hm : min a q=q := Nat.min_eq_right (by dsimp [a]; omega)
    apply hs a q ha hm
    apply (terminalTest_iff a q).1
    have h0 : a≠0 := by dsimp [a]; omega
    have h1 : q%2=1 ∧ a≥q+5 := by dsimp [a]; omega
    simp only [terminalTest,if_neg h0,if_pos h1,List.contains_iff_mem]
    rw [show a-q-5=0 by dsimp [a]; omega,show q+3=3*((q+3)/3)+1 by omega]
    exact (fone _ _).2 (Or.inl rfl)
  · let a := q+2
    have ha : a%2=0 := by dsimp [a]; omega
    have hm : min a q=q := Nat.min_eq_right (by dsimp [a]; omega)
    apply hs a q ha hm
    apply (terminalTest_iff a q).1
    have h0 : a≠0 := by dsimp [a]; omega
    have h1 : ¬(q%2=1 ∧ a≥q+5) := by omega
    have h2 : ¬(q%2=0 ∧ a≥q+3) := by dsimp [a]; omega
    have h3 : a%2≠1 := by omega
    have h4 : a=q+2 := rfl
    simp only [terminalTest,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos h4,List.contains_iff_mem]
    rw [show a=3*(a/3)+1 by dsimp [a]; omega]
    exact (fone _ _).2 (Or.inl rfl)

/-- Complete classification of positive even safe rows. -/
theorem even_safe_row_iff (q : Nat) (hq : 0<q) (he : q%2=0) :
    SafeRow q ↔ ∃ w, Cantor w ∧ 2≤w ∧ (q=3*w ∨ q=3*w-2) := by
  constructor
  · intro hs
    have hb : q%6≠2 := fun h => bad_row_mod_six q (Or.inr h) hs
    have hcase : q%6=0 ∨ q%6=4 := by omega
    rcases hcase with h | h
    · let w := q/3
      have hew : w%2=0 := by dsimp [w]; omega
      have hw : 2≤w := by dsimp [w]; omega
      have eq : q=3*w := by dsimp [w]; omega
      exact ⟨w,(safe_row_three_iff w hw hew).1 (eq ▸ hs),hw,Or.inl eq⟩
    · let w := (q+2)/3
      have hew : w%2=0 := by dsimp [w]; omega
      have hw : 2≤w := by dsimp [w]; omega
      have eq : q=3*w-2 := by dsimp [w]; omega
      exact ⟨w,(safe_row_three_minus_two_iff w hw hew).1 (eq ▸ hs),hw,Or.inr eq⟩
  · rintro ⟨w,hc,hw,h | h⟩ <;> subst q <;> exact cantor_four_rows hc hw _ (by omega) (by omega)

/-- Any run of four positive safe rows is exactly one Cantor band. -/
theorem four_safe_rows_iff (q : Nat) (hq : 0<q) :
    (∀ j, j<4 → SafeRow (q+j)) ↔ ∃ w, Cantor w ∧ 2≤w ∧ q=3*w-3 := by
  constructor
  · intro h
    have hmod (j : Nat) (hj : j<4) : (q+j)%6≠1 ∧ (q+j)%6≠2 := by
      constructor
      · intro hh; exact bad_row_mod_six _ (Or.inl hh) (h j hj)
      · intro hh; exact bad_row_mod_six _ (Or.inr hh) (h j hj)
    have h0 := hmod 0 (by omega)
    have h1 := hmod 1 (by omega)
    have h2 := hmod 2 (by omega)
    have h3 := hmod 3 (by omega)
    have hm : q%6=3 := by omega
    let w := (q+3)/3
    have he : w%2=0 := by dsimp [w]; omega
    have hw : 2≤w := by dsimp [w]; omega
    have eq : q+3=3*w := by dsimp [w]; omega
    have hc : Cantor w := (safe_row_three_iff w hw he).1 (eq ▸ h 3 (by omega))
    exact ⟨w,hc,hw,by omega⟩
  · rintro ⟨w,hc,hw,h⟩ j hj
    subst q
    exact cantor_four_rows hc hw _ (by omega) (by omega)

/-- Four is the maximum possible number of consecutive positive safe rows. -/
theorem no_five_safe_rows (q : Nat) (hq : 0<q) : ¬(∀ j, j<5 → SafeRow (q+j)) := by
  intro h
  obtain ⟨w,hc,hw,he⟩ := (four_safe_rows_iff q hq).1 (fun j hj => h j (by omega))
  have hp := (cantor_triple hc).1
  have hbad : (q+4)%6=1 := by omega
  exact bad_row_mod_six _ (Or.inl hbad) (h 4 (by omega))

#print axioms cantor_four_rows
#print axioms safe_even_necessary
#print axioms even_safe_row_iff
#print axioms four_safe_rows_iff
#print axioms no_five_safe_rows
end BB6.Agent27FailureBudgetDecoder
