import FailureBudgetNearPower

namespace BB6.Agent27FailureBudgetDecoder
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- Only matching-parity budgets occur in any nontrivial source branch
    from an even-first-counter state. -/
def MatchEmpty (b : Nat) : Prop :=
  ∀ a ∈ failureBudgets b, a%2≠b%2

def OnlyZero (b : Nat) : Prop :=
  ∀ a ∈ failureBudgets b, a%2=b%2 → a=0

private theorem onlyZero_of_empty {b : Nat} (h : MatchEmpty b) : OnlyZero b := by
  intro a ha hp
  exact False.elim (h a ha hp)

private theorem match_zero : MatchEmpty 0 := by
  intro a h
  rw [failureBudgets] at h
  simp at h

private theorem match_one : MatchEmpty 1 := by
  have h0 : failureBudgets 0 = [] := by rw [failureBudgets]; simp
  have h1 : failureBudgets 1 = [0] := by rw [failureBudgets]; simp [h0]
  intro a ha
  simp [h1] at ha
  subst a
  decide

/-- The down-shift loses precisely the possible budget zero. -/
theorem match_three_iff (q : Nat) (hq : 0<q) :
    MatchEmpty (3*q) ↔ OnlyZero (q-1) := by
  constructor
  · intro h a ha hp
    by_cases hz : a=0
    · exact hz
    · have hm : a-1 ∈ failureBudgets (3*q) := (fthree q hq (a-1)).2 (by
        rw [show a-1+1=a by omega]; exact ha)
      exact False.elim (h _ hm (by omega))
  · intro h a ha hp
    have hh := h (a+1) ((fthree q hq a).1 ha) (by omega)
    omega

/-- The residue-one branch introduces budget zero exactly when it is
    matching parity (q odd). -/
theorem match_one_iff (q : Nat) :
    MatchEmpty (3*q+1) ↔ q%2=0 ∧ MatchEmpty q := by
  constructor
  · intro h
    have hzero : 0 ∈ failureBudgets (3*q+1) := (fone q 0).2 (Or.inl rfl)
    have hp := h 0 hzero
    refine ⟨by omega,?_⟩
    intro a ha he
    have hm := (fone q (a+1)).2 (Or.inr ⟨a,ha,rfl⟩)
    exact h _ hm (by omega)
  · rintro ⟨hq,h⟩ a ha hp
    rcases (fone q a).1 ha with hz | ⟨x,hx,he⟩
    · omega
    · exact h x hx (by omega)

/-- The special zero-budget residue-two branch contributes only when
    q is even and its own zero budget fails. -/
theorem match_two_iff (q : Nat) :
    MatchEmpty (3*q+2) ↔ MatchEmpty (q+1) ∧ (q%2=0 → 0∉failureBudgets q) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro a ha hp
      have hm := (ftwo q (a+1)).2 (Or.inr ⟨a,ha,rfl⟩)
      exact h _ hm (by omega)
    · intro hq hz
      have hm := (ftwo q 0).2 (Or.inl ⟨rfl,hz⟩)
      exact h 0 hm (by omega)
  · rintro ⟨h,hz⟩ a ha hp
    rcases (ftwo q a).1 ha with ⟨he,hq⟩ | ⟨x,hx,he⟩
    · exact hz (by omega) hq
    · exact h x hx (by omega)

private theorem onlyZero_one (q : Nat) (h : MatchEmpty q) : OnlyZero (3*q+1) := by
  intro a ha hp
  rcases (fone q a).1 ha with hz | ⟨x,hx,he⟩
  · exact hz
  · exact False.elim (h x hx (by omega))

/-- Natural numbers with ternary digits restricted to 0 and 2. -/
inductive Cantor : Nat → Prop where
  | zero : Cantor 0
  | append0 {v : Nat} : Cantor v → Cantor (3*v)
  | append2 {v : Nat} : Cantor v → Cantor (3*v+2)

/-- Every Cantor number is even and has three consecutive empty
    matching-parity failure spectra, including the saturated zero edge. -/
theorem cantor_triple {v : Nat} (h : Cantor v) :
    v%2=0 ∧ MatchEmpty (v-1) ∧ MatchEmpty v ∧ MatchEmpty (v+1) := by
  induction h with
  | zero => exact ⟨rfl,match_zero,match_zero,match_one⟩
  | @append0 v hv ih =>
    rcases ih with ⟨he,hm,h,hp⟩
    by_cases hz : v=0
    · subst v; exact ⟨rfl,match_zero,match_zero,match_one⟩
    · refine ⟨by omega,?_,?_,?_⟩
      · rw [show 3*v-1=3*(v-1)+2 by omega,match_two_iff]
        constructor
        · rw [show v-1+1=v by omega]; exact h
        · intro h'; omega
      · exact (match_three_iff v (by omega)).2 (onlyZero_of_empty hm)
      · exact (match_one_iff v).2 ⟨he,h⟩
  | @append2 v hv ih =>
    rcases ih with ⟨he,hm,h,hp⟩
    refine ⟨by omega,?_,?_,?_⟩
    · rw [show 3*v+2-1=3*v+1 by omega]
      exact (match_one_iff v).2 ⟨he,h⟩
    · apply (match_two_iff v).2
      exact ⟨hp,fun _ hz => h 0 hz (by omega)⟩
    · rw [show 3*v+2+1=3*(v+1) by omega]
      apply (match_three_iff (v+1) (by omega)).2
      simpa using onlyZero_of_empty h

/-- Exact converse: among even numbers the left and right empty-spectrum
    pair conditions both characterize the ternary Cantor integers. -/
theorem cantor_of_pair (v : Nat) (he : v%2=0) :
    ((MatchEmpty (v-1) ∧ MatchEmpty v) → Cantor v) ∧
    ((MatchEmpty v ∧ MatchEmpty (v+1)) → Cantor v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases hz : v=0
    · subst v; exact ⟨fun _ => .zero,fun _ => .zero⟩
    let q := v/3
    have hq : q<v := by dsimp [q]; omega
    by_cases h0 : v%3=0
    · have hv : v=3*q := by dsimp [q]; omega
      have hqe : q%2=0 := by omega
      have hqp : 0<q := by omega
      have hleft : MatchEmpty (3*q-1) → MatchEmpty q := by
        rw [show 3*q-1=3*(q-1)+2 by omega,match_two_iff]
        rw [show q-1+1=q by omega]
        exact And.left
      have hmid : MatchEmpty (3*q) → MatchEmpty (q-1) := by
        intro h a ha hp
        have hh := (match_three_iff q hqp).1 h a ha hp
        omega
      have hright : MatchEmpty (3*q+1) → MatchEmpty q := fun h => ((match_one_iff q).1 h).2
      constructor
      · rintro ⟨hl,hm⟩
        rw [hv] at hl hm ⊢
        exact .append0 ((ih q hq hqe).1 ⟨hmid hm,hleft hl⟩)
      · rintro ⟨hm,hr⟩
        rw [hv] at hm hr ⊢
        exact .append0 ((ih q hq hqe).1 ⟨hmid hm,hright hr⟩)
    · by_cases h1 : v%3=1
      · have hv : v=3*q+1 := by dsimp [q]; omega
        have hbad : ¬MatchEmpty v := by
          rw [hv,match_one_iff]
          omega
        exact ⟨fun h => False.elim (hbad h.2),fun h => False.elim (hbad h.1)⟩
      · have hv : v=3*q+2 := by dsimp [q]; omega
        have hqe : q%2=0 := by omega
        have hmid : MatchEmpty (3*q+2) → MatchEmpty (q+1) ∧ 0∉failureBudgets q := by
          intro h
          obtain ⟨ha,hb⟩ := (match_two_iff q).1 h
          exact ⟨ha,hb hqe⟩
        have hleft : MatchEmpty (3*q+2-1) → MatchEmpty q := by
          rw [show 3*q+2-1=3*q+1 by omega,match_one_iff]
          exact And.right
        have hright : MatchEmpty (3*q+2+1) → OnlyZero q := by
          rw [show 3*q+2+1=3*(q+1) by omega,match_three_iff (q+1) (by omega)]
          simp
        constructor
        · rintro ⟨hl,hm⟩
          rw [hv] at hl hm ⊢
          exact .append2 ((ih q hq hqe).2 ⟨hleft hl,(hmid hm).1⟩)
        · rintro ⟨hm,hr⟩
          rw [hv] at hm hr ⊢
          obtain ⟨hh,hz⟩ := hmid hm
          have hqempty : MatchEmpty q := by
            intro a ha hp
            have hza := hright hr a ha hp
            subst a
            exact hz ha
          exact .append2 ((ih q hq hqe).2 ⟨hqempty,hh⟩)

theorem even_pair_iff_cantor (v : Nat) (he : v%2=0) :
    (MatchEmpty (v-1) ∧ MatchEmpty v ↔ Cantor v) ∧
    (MatchEmpty v ∧ MatchEmpty (v+1) ↔ Cantor v) := by
  have h := cantor_of_pair v he
  exact ⟨⟨h.1,fun hc => ⟨(cantor_triple hc).2.1,(cantor_triple hc).2.2.1⟩⟩,
    ⟨h.2,fun hc => ⟨(cantor_triple hc).2.2.1,(cantor_triple hc).2.2.2⟩⟩⟩

/-- A four-row band depends on five matching-parity spectra only. -/
def MatchBand (p : Nat) : Prop :=
    MatchEmpty (p-1) ∧ MatchEmpty (p-2) ∧ MatchEmpty (p-3) ∧
    MatchEmpty (p-4) ∧ MatchEmpty (p-6)

private theorem cantor_band {v : Nat} (hv : Cantor v) (hpos : 2≤v) : MatchBand (9*v+3) := by
  rcases cantor_triple hv with ⟨he,hm,h,hp⟩
  have hu0 : MatchEmpty (3*v+1) := (match_one_iff v).2 ⟨he,h⟩
  have hu1 : MatchEmpty (3*v) := (match_three_iff v (by omega)).2 (onlyZero_of_empty hm)
  have hu2 : MatchEmpty (3*v-1) := by
    rw [show 3*v-1=3*(v-1)+2 by omega,match_two_iff]
    constructor
    · rw [show v-1+1=v by omega]; exact h
    · intro h'; omega
  have hu3 : OnlyZero (3*v-2) := by
    rw [show 3*v-2=3*(v-1)+1 by omega]
    exact onlyZero_one _ hm
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show 9*v+3-1=3*(3*v)+2 by omega,match_two_iff]
    exact ⟨hu0,fun _ hz => hu1 0 hz (by omega)⟩
  · rw [show 9*v+3-2=3*(3*v)+1 by omega,match_one_iff]
    exact ⟨by omega,hu1⟩
  · rw [show 9*v+3-3=3*(3*v) by omega]
    exact (match_three_iff (3*v) (by omega)).2 (onlyZero_of_empty hu2)
  · rw [show 9*v+3-4=3*(3*v-1)+2 by omega,match_two_iff]
    constructor
    · rw [show 3*v-1+1=3*v by omega]; exact hu1
    · intro h'; omega
  · rw [show 9*v+3-6=3*(3*v-1) by omega,match_three_iff (3*v-1) (by omega)]
    rw [show 3*v-1-1=3*v-2 by omega]
    exact hu3

private theorem match_safe_even (q a d : Nat) (hq : 0<q) (he : q%2=0)
    (ha : a%2=0) (hm : min a d=q)
    (h2 : MatchEmpty (q+2)) (h1 : MatchEmpty (q+1)) (hn : MatchEmpty (q-1)) :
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
      exact h2 _ t (by omega)
    · have hh : ¬(q%2=0 ∧ a≥q+3) := by omega
      by_cases hg : a=q+2
      · simp [terminalTest,h0,hodd,hh,ha1,hg,he] at t
        exact h2 0 t (by omega)
      · have eq : a=q := by omega
        subst a
        have hq1 : q%2≠1 := by omega
        simp [terminalTest,h0,hodd,hh,ha1,hg,hq1] at t
        exact h1 _ t (by omega)
  · have hlt : a≤d := by omega
    rw [Nat.min_eq_left hlt] at hm
    subst a
    have hodd : ¬(d%2=1 ∧ q≥d+5) := by omega
    have heven : ¬(d%2=0 ∧ q≥d+3) := by omega
    have hg : q≠d+2 := by omega
    by_cases hd : d%2=1
    · simp only [terminalTest,if_neg h0,if_neg hodd,if_neg heven,if_neg ha1,if_neg hg,if_pos hd,List.contains_iff_mem] at t
      exact hn _ t (by omega)
    · simp only [terminalTest,if_neg h0,if_neg hodd,if_neg heven,if_neg ha1,if_neg hg,if_neg hd,List.contains_iff_mem] at t
      exact h1 _ t (by omega)

private theorem match_safe_odd (q a d : Nat) (hq : q%2=1)
    (ha : a%2=0) (hm : min a d=q)
    (h3 : MatchEmpty (q+3)) (h0 : MatchEmpty q) (h2 : MatchEmpty (q+2)) :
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
    exact h3 _ t (by omega)
  · have hh : ¬(q%2=1 ∧ a≥q+5) := by omega
    simp only [terminalTest,if_neg haz,if_neg hh,if_neg heven,if_neg ha1,if_neg hg,if_pos hq,List.contains_iff_mem] at t
    have hcases : a=q+1 ∨ a=q+3 := by omega
    rcases hcases with h | h
    · have hh : a-1=q := by omega
      rw [hh] at t
      exact h0 _ t (by omega)
    · have hh : a-1=q+2 := by omega
      rw [hh] at t
      exact h2 _ t (by omega)

/-- Four whole terminal-free rows at every nonzero Cantor integer v,
    independent of the other counter's size. -/
theorem cantor_terminal_free {v a d : Nat} (hv : Cantor v) (hpos : 2≤v)
    (ha : a%2=0) (hlo : 9*v-3≤min a d) (hhi : min a d≤9*v) :
    highLevelNext (.D a d) ≠ none := by
  let p := 9*v+3
  have hp : 9≤p := by dsimp [p]; omega
  have he := (cantor_triple hv).1
  have hodd : p%2=1 := by dsimp [p]; omega
  have h := cantor_band hv hpos
  change MatchBand p at h
  have hl : p-6≤min a d := by dsimp [p]; omega
  have hh : min a d≤p-3 := by dsimp [p]; omega
  rcases h with ⟨h1,h2,h3,h4,h6⟩
  have hc : min a d=p-6 ∨ min a d=p-5 ∨ min a d=p-4 ∨ min a d=p-3 := by omega
  rcases hc with h | h | h | h
  · apply match_safe_odd (p-6) a d (by omega) ha h
    · rw [show p-6+3=p-3 by omega]; exact h3
    · exact h6
    · rw [show p-6+2=p-4 by omega]; exact h4
  · apply match_safe_even (p-5) a d (by omega) (by omega) ha h
    · rw [show p-5+2=p-3 by omega]; exact h3
    · rw [show p-5+1=p-4 by omega]; exact h4
    · rw [show p-5-1=p-6 by omega]; exact h6
  · apply match_safe_odd (p-4) a d (by omega) ha h
    · rw [show p-4+3=p-1 by omega]; exact h1
    · exact h4
    · rw [show p-4+2=p-2 by omega]; exact h2
  · apply match_safe_even (p-3) a d (by omega) (by omega) ha h
    · rw [show p-3+2=p-1 by omega]; exact h1
    · rw [show p-3+1=p-2 by omega]; exact h2
    · rw [show p-3-1=p-4 by omega]; exact h4

#print axioms cantor_triple
#print axioms even_pair_iff_cantor
#print axioms cantor_terminal_free
end BB6.Agent27FailureBudgetDecoder
