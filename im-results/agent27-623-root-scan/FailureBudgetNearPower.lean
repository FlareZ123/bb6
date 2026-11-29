import FailureBudgetDecoder

namespace BB6.Agent27FailureBudgetDecoder
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

private theorem f0 : failureBudgets 0 = [] := by rw [failureBudgets]; simp
private theorem fthree (p : Nat) (hp : 0<p) (a : Nat) :
    a ∈ failureBudgets (3*p) ↔ a+1 ∈ failureBudgets (p-1) := by
  rw [failureBudgets]
  have hne : 3*p≠0 := by omega
  have hm : 3*p%3=0 := by omega
  have hd : 3*p/3=p := by omega
  simp only [if_neg hne,if_pos hm,hd,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,h⟩
    by_cases hz : x=0
    · simp [hz] at h
    · simp [hz] at h
      have he : x=a+1 := by omega
      simpa [he] using hx
  · intro h
    exact ⟨a+1,h,by simp⟩

private theorem fone (p a : Nat) : a ∈ failureBudgets (3*p+1) ↔
    a=0 ∨ ∃ x, x ∈ failureBudgets p ∧ a=x+1 := by
  rw [failureBudgets]
  have h0 : 3*p+1≠0 := by omega
  have h1 : (3*p+1)%3≠0 := by omega
  have h2 : (3*p+1)%3=1 := by omega
  have h3 : (3*p+1)/3=p := by omega
  simp only [if_neg h0,if_neg h1,if_pos h2,h3,List.mem_cons,List.mem_map]
  constructor <;> intro h <;> rcases h with h | ⟨x,hx,he⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,hx,by omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,hx,by omega⟩

private theorem ftwo (p a : Nat) : a ∈ failureBudgets (3*p+2) ↔
    (a=0 ∧ 0 ∈ failureBudgets p) ∨ ∃ x, x ∈ failureBudgets (p+1) ∧ a=x+1 := by
  rw [failureBudgets]
  have h0 : 3*p+2≠0 := by omega
  have h1 : (3*p+2)%3≠0 := by omega
  have h2 : (3*p+2)%3≠1 := by omega
  have h3 : (3*p+2)/3=p := by omega
  simp only [if_neg h0,if_neg h1,if_neg h2,h3]
  by_cases h : 0 ∈ failureBudgets p
  · simp [h,List.mem_map, Nat.succ_eq_add_one, eq_comm]
  · simp [h,List.mem_map, Nat.succ_eq_add_one, eq_comm]

/-- Six neighboring lists suffice for a four-row terminal-free band. -/
def SafeBand (p : Nat) : Prop :=
    (∀ a ∈ failureBudgets p, a=0) ∧
    (∀ a ∈ failureBudgets (p-1), a=1) ∧
    (∀ a ∈ failureBudgets (p-2), a=0 ∨ a=2) ∧
    (∀ a ∈ failureBudgets (p-3), a=1) ∧
    (∀ a ∈ failureBudgets (p-4), a=0 ∨ a=2) ∧
    (∀ a ∈ failureBudgets (p-6), a=0)

private theorem safeBand_base : SafeBand 9 := by
  have h1 : failureBudgets 1 = [0] := by rw [failureBudgets]; simp [f0]
  have h2 : failureBudgets 2 = [1] := by rw [failureBudgets]; simp [f0,h1]
  have h3 : failureBudgets 3 = [] := by rw [failureBudgets]; simp [f0]
  have h4 : failureBudgets 4 = [0,1] := by rw [failureBudgets]; simp [h1]
  have h5 : failureBudgets 5 = [0,2] := by rw [failureBudgets]; simp [h1,h2]
  have h6 : failureBudgets 6 = [] := by rw [failureBudgets]; simp [h1]
  have h7 : failureBudgets 7 = [0,2] := by rw [failureBudgets]; simp [h2]
  have h8 : failureBudgets 8 = [] := by rw [failureBudgets]; simp [h2,h3]
  have h9 : failureBudgets 9 = [0] := by rw [failureBudgets]; simp [h2]
  simp [SafeBand,h1,h2,h3,h4,h5,h6,h7,h8,h9]

private theorem safeBand_step (p : Nat) (hp : 9≤p) (h : SafeBand p) : SafeBand (3*p) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h6⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    have hx := h1 (a+1) ((fthree p (by omega) a).mp ha)
    omega
  · intro a ha
    rw [show 3*p-1=3*(p-1)+2 by omega,ftwo] at ha
    rcases ha with ⟨_,hh⟩ | ⟨x,hx,he⟩
    · have := h1 0 hh; omega
    · rw [show p-1+1=p by omega] at hx
      have := h0 x hx; omega
  · intro a ha
    rw [show 3*p-2=3*(p-1)+1 by omega,fone] at ha
    rcases ha with h | ⟨x,hx,he⟩
    · exact Or.inl h
    · have := h1 x hx; omega
  · intro a ha
    rw [show 3*p-3=3*(p-1) by omega,fthree (p-1) (by omega)] at ha
    rw [show p-1-1=p-2 by omega] at ha
    have := h2 (a+1) ha; omega
  · intro a ha
    rw [show 3*p-4=3*(p-2)+2 by omega,ftwo] at ha
    rcases ha with ⟨h,_⟩ | ⟨x,hx,he⟩
    · exact Or.inl h
    · rw [show p-2+1=p-1 by omega] at hx
      have := h1 x hx; omega
  · intro a ha
    rw [show 3*p-6=3*(p-2) by omega,fthree (p-2) (by omega)] at ha
    rw [show p-2-1=p-3 by omega] at ha
    have := h3 (a+1) ha; omega

theorem safeBand_pow (k : Nat) : SafeBand (3^(k+2)) := by
  induction k with
  | zero => exact safeBand_base
  | succ k ih =>
    have hp : 9≤3^(k+2) := by
      have h := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤k+2 by omega)
      exact h
    rw [show k+1+2=k+2+1 by omega,Nat.pow_succ,Nat.mul_comm]
    exact safeBand_step _ hp ih

private theorem safe_even (q a d : Nat) (hq : 0<q) (he : q%2=0)
    (ha : a%2=0) (hm : min a d=q)
    (h2 : ∀ x ∈ failureBudgets (q+2), x=1)
    (h1 : ∀ x ∈ failureBudgets (q+1), x=0 ∨ x=2)
    (hn : ∀ x ∈ failureBudgets (q-1), x≤2) :
    highLevelNext (.D a d) ≠ none := by
  intro ht
  have t := (terminalTest_iff a d).2 ht
  have h0 : a≠0 := by omega
  have ha1 : a%2≠1 := by omega
  by_cases hle : d≤a
  · rw [Nat.min_eq_right hle] at hm
    subst d
    have hodd : ¬(q%2=1 ∧ a≥q+5) := by omega
    by_cases hf : a≥q+3
    · have hh : q%2=0 ∧ a≥q+3 := ⟨he,hf⟩
      simp [terminalTest,h0,hodd,hh] at t
      have := h2 _ t; omega
    · have hh : ¬(q%2=0 ∧ a≥q+3) := by omega
      by_cases hg : a=q+2
      · simp [terminalTest,h0,hodd,hh,ha1,hg,he] at t
        have := h2 0 t; omega
      · have eq : a=q := by omega
        subst a
        have hq1 : q%2≠1 := by omega
        simp [terminalTest,h0,hodd,hh,ha1,hg,hq1] at t
        have := h1 _ t; omega
  · have hlt : a≤d := by omega
    rw [Nat.min_eq_left hlt] at hm
    subst a
    have hodd : ¬(d%2=1 ∧ q≥d+5) := by omega
    have heven : ¬(d%2=0 ∧ q≥d+3) := by omega
    have hg : q≠d+2 := by omega
    by_cases hd : d%2=1
    · simp only [terminalTest,if_neg h0,if_neg hodd,if_neg heven,if_neg ha1,if_neg hg,if_pos hd,List.contains_iff_mem] at t
      have := hn _ t; omega
    · simp only [terminalTest,if_neg h0,if_neg hodd,if_neg heven,if_neg ha1,if_neg hg,if_neg hd,List.contains_iff_mem] at t
      have := h1 _ t; omega

private theorem safe_odd (q a d : Nat) (hq : q%2=1)
    (ha : a%2=0) (hm : min a d=q)
    (h3 : ∀ x ∈ failureBudgets (q+3), x=1)
    (h0 : ∀ x ∈ failureBudgets q, x=0 ∨ x=2)
    (h2 : ∀ x ∈ failureBudgets (q+2), x=0 ∨ x=2) :
    highLevelNext (.D a d) ≠ none := by
  intro ht
  have t := (terminalTest_iff a d).2 ht
  have hle : d≤a := by
    by_cases hh : d≤a
    · exact hh
    · have he := Nat.min_eq_left (show a≤d by omega)
      omega
  rw [Nat.min_eq_right hle] at hm
  subst d
  have haz : a≠0 := by omega
  have ha1 : a%2≠1 := by omega
  have heven : ¬(q%2=0 ∧ a≥q+3) := by omega
  have hg : a≠q+2 := by omega
  by_cases hf : a≥q+5
  · have hh : q%2=1 ∧ a≥q+5 := ⟨hq,hf⟩
    simp [terminalTest,haz,hh] at t
    have := h3 _ t; omega
  · have hh : ¬(q%2=1 ∧ a≥q+5) := by omega
    simp only [terminalTest,if_neg haz,if_neg hh,if_neg heven,if_neg ha1,if_neg hg,if_pos hq,List.contains_iff_mem] at t
    have hcases : a=q+1 ∨ a=q+3 := by omega
    rcases hcases with h | h
    · have hh : a-1=q := by omega
      rw [hh] at t
      have := h0 _ t; omega
    · have hh : a-1=q+2 := by omega
      rw [hh] at t
      have := h2 _ t; omega

/-- Entire consecutive bands of prepared states survive one accelerated
    transition, for all powers of three and arbitrarily large other counter. -/
theorem near_power_terminal_free (k a d : Nat) (ha : a%2=0)
    (hlo : 3^(k+2)-6≤min a d) (hhi : min a d≤3^(k+2)-3) :
    highLevelNext (.D a d) ≠ none := by
  let p := 3^(k+2)
  have hp : 9≤p := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤k+2 by omega)
  have pow_odd (n : Nat) : 3^n%2=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have hodd : p%2=1 := pow_odd _
  have h := safeBand_pow k
  change SafeBand p at h
  change p-6≤min a d at hlo
  change min a d≤p-3 at hhi
  rcases h with ⟨h0,h1,h2,h3,h4,h6⟩
  have hc : min a d=p-6 ∨ min a d=p-5 ∨ min a d=p-4 ∨ min a d=p-3 := by omega
  rcases hc with h | h | h | h
  · apply safe_odd (p-6) a d (by omega) ha h
    · rw [show p-6+3=p-3 by omega]; exact h3
    · intro x hx; have := h6 x hx; omega
    · rw [show p-6+2=p-4 by omega]; exact h4
  · apply safe_even (p-5) a d (by omega) (by omega) ha h
    · rw [show p-5+2=p-3 by omega]; exact h3
    · rw [show p-5+1=p-4 by omega]; exact h4
    · intro x hx; rw [show p-5-1=p-6 by omega] at hx; have := h6 x hx; omega
  · apply safe_odd (p-4) a d (by omega) ha h
    · rw [show p-4+3=p-1 by omega]; exact h1
    · exact h4
    · rw [show p-4+2=p-2 by omega]; exact h2
  · apply safe_even (p-3) a d (by omega) (by omega) ha h
    · rw [show p-3+2=p-1 by omega]; exact h1
    · rw [show p-3+1=p-2 by omega]; exact h2
    · intro x hx; rw [show p-3-1=p-4 by omega] at hx; have := h4 x hx; omega

#print axioms safeBand_pow
#print axioms near_power_terminal_free
end BB6.Agent27FailureBudgetDecoder
