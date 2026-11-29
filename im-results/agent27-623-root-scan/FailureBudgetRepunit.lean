import FailureBudgetNearPower

namespace BB6.Agent27FailureBudgetDecoder

def repunit : Nat → Nat
  | 0 => 0
  | n+1 => 3*repunit n+1

theorem repunit_mem (n a : Nat) (ha : a<n) : a∈failureBudgets (repunit n) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [repunit,fone]
    by_cases h : a=0
    · exact Or.inl h
    · exact Or.inr ⟨a-1,ih (a-1) (by omega),by omega⟩

theorem repunit_plus_one_mem (n a : Nat) (ha : a+2≤n) : a∈failureBudgets (repunit n+1) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [repunit,show 3*repunit n+1+1=3*repunit n+2 by omega,ftwo]
    by_cases h : a=0
    · exact Or.inl ⟨h,repunit_mem n 0 (by omega)⟩
    · exact Or.inr ⟨a-1,ih (a-1) (by omega),by omega⟩

/-- A whole interval of fatal budgets survives any perturbation of the
    repunit block by at most 3^m. No fixed-offset restriction. -/
theorem repunit_near_interval (m n c a : Nat) (hc : c≤3^m)
    (hlo : m≤a) (hhi : a+m+2≤n) : a∈failureBudgets (repunit (n+m)+c) := by
  induction m generalizing c a with
  | zero =>
    simp only [Nat.add_zero,Nat.pow_zero] at hc ⊢
    have h : c=0 ∨ c=1 := by omega
    rcases h with rfl|rfl
    · simpa using repunit_mem n a (by omega)
    · exact repunit_plus_one_mem n a (by omega)
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,repunit]
    rw [Nat.pow_succ] at hc
    let q := repunit (n+m)
    change a∈failureBudgets (3*q+1+c)
    have hmod : c%3=0 ∨ c%3=1 ∨ c%3=2 := by omega
    rcases hmod with h|h|h
    · rw [show 3*q+1+c=3*(q+c/3)+1 by omega,fone]
      exact Or.inr ⟨a-1,ih (c/3) (a-1) (by omega) (by omega) (by omega),by omega⟩
    · rw [show 3*q+1+c=3*(q+c/3)+2 by omega,ftwo]
      refine Or.inr ⟨a-1,?_,by omega⟩
      rw [show q+c/3+1=q+(c/3+1) by omega]
      exact ih (c/3+1) (a-1) (by omega) (by omega) (by omega)
    · rw [show 3*q+1+c=3*(q+c/3+1) by omega,fthree _ (by omega)]
      rw [show q+c/3+1-1=q+c/3 by omega]
      exact ih (c/3) (a+1) (by omega) (by omega) (by omega)

open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- Any fatal budget at an odd second counter gives a literal terminal. -/
theorem odd_min_fatal (d A : Nat) (hd : d%2=1) (h : A∈failureBudgets (d+3)) :
    highLevelNext (.D (d+5+A) d)=none := by
  apply (terminalTest_iff _ _).1
  simp only [terminalTest,if_neg (show d+5+A≠0 by omega),
    if_pos (show d%2=1 ∧ d+5+A≥d+5 by omega),List.contains_iff_mem]
  rw [show d+5+A-d-5=A by omega]
  exact h

/-- With an even first counter, odd minimum means the second counter
    equals that minimum, regardless of the gap. -/
theorem odd_min_eq_second (a d q : Nat) (ha : a%2=0) (hq : q%2=1)
    (hmin : min a d=q) : d=q ∧ q≤a := by
  by_cases h : a≤d
  · rw [Nat.min_eq_left h] at hmin; omega
  · rw [Nat.min_eq_right (by omega : d≤a)] at hmin; omega

#print axioms repunit_near_interval
#print axioms odd_min_fatal
#print axioms odd_min_eq_second
end BB6.Agent27FailureBudgetDecoder

namespace BB6.Agent27FailureBudgetDecoder
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

theorem repunit_parity (n : Nat) : repunit n%2=n%2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repunit]; omega

theorem repunit_ge (n : Nat) : n≤repunit n := by
  induction n with
  | zero => decide
  | succ n ih => rw [repunit]; omega

private theorem exp_bound_aux (n : Nat) : 18*(n+5)+15≤3^(n+5) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+5=n+5+1 by omega,Nat.pow_succ]; omega

theorem exp_bound (m : Nat) (hm : 5≤m) : 18*m+15≤3^m := by
  have h := exp_bound_aux (m-5)
  rwa [show m-5+5=m by omega] at h

def bandRow (m t r : Nat) := repunit (12*m+7)+18*t+6*r

theorem bandRow_parity (m t r : Nat) : bandRow m t r%2=1 := by
  unfold bandRow
  have h := repunit_parity (12*m+7)
  omega

theorem bandRow_big (m t r : Nat) (hm : 5≤m) : 14<bandRow m t r := by
  have h := repunit_ge (12*m+7)
  unfold bandRow
  omega

private theorem log_pow_bound_aux (n : Nat) : 2*(n+3+1)≤2^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+3=n+3+1 by omega,Nat.pow_succ]; omega

theorem large_row_budget (q : Nat) (hq : 14<q) : 2*(q.log2+1)≤q := by
  have hlog : 3≤q.log2 := (Nat.le_log2 (by omega : q≠0)).2 (by omega)
  have h := log_pow_bound_aux (q.log2-3)
  rw [show q.log2-3+3=q.log2 by omega] at h
  exact Nat.le_trans h (Nat.log2_self_le (by omega))

/-- A row in each candidate triple has 4m+1 distinct even-first fatal
    states. The conclusion holds for every row in the triple, not just a
    selected member. -/
theorem many_odd_terminals (m t r s : Nat) (hm : 5≤m) (ht : t≤m)
    (hr : r≤2) (hs : s≤4*m) :
    let q := bandRow m t r
    let a := q+5+2*m+2*s
    q%2=1 ∧ a%2=0 ∧ min a q=q ∧ highLevelNext (.D a q)=none := by
  dsimp
  let q := bandRow m t r
  have hpar := bandRow_parity m t r
  have hc : 18*t+6*r+3≤3^m := Nat.le_trans (by omega) (exp_bound m hm)
  have hmem := repunit_near_interval m (11*m+7) (18*t+6*r+3) (2*m+2*s)
    hc (by omega) (by omega)
  have heq : repunit (11*m+7+m)+(18*t+6*r+3)=q+3 := by
    rw [show 11*m+7+m=12*m+7 by omega]
    dsimp [q,bandRow]; omega
  rw [heq] at hmem
  refine ⟨hpar,by omega,Nat.min_eq_right (by omega),?_⟩
  have h := odd_min_fatal q (2*m+2*s) hpar hmem
  rw [show q+5+(2*m+2*s)=q+5+2*m+2*s by omega] at h
  exact h

/-- The triples have disjoint row sets, and each row has distinct first
    coordinates. These are explicit arithmetic injections for the count. -/
theorem band_pairs_injective (m t r s t' r' s' : Nat) (hr : r≤2) (hr' : r'≤2)
    (he : (bandRow m t r+5+2*m+2*s,bandRow m t r) =
          (bandRow m t' r'+5+2*m+2*s',bandRow m t' r')) :
    t=t' ∧ r=r' ∧ s=s' := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only at h1 h2
  unfold bandRow at h1 h2
  omega

/-- An abstract but fully proved composition with any source-certified
    no-parent and root-exclusion gates. Every odd minimum in a blocked
    row is root-inaccessible, regardless of the terminal condition. -/
theorem excluded_odd_minimum (Blocked : Nat→Prop)
    (run : Nat→Option HighLevelState)
    (exclude : ∀ n x y, 14<y → 2*(y.log2+1)≤x → Blocked y → run n≠some (.D x y))
    (q : Nat) (hq : 14<q) (hp : q%2=1) (hb : Blocked q) :
    ∀ n a d, a%2=0 → min a d=q → run n≠some (.D a d) := by
  intro n a d ha hmin
  obtain ⟨he,hle⟩ := odd_min_eq_second a d q ha hp hmin
  subst d
  exact exclude n a q hq (Nat.le_trans (large_row_budget q hq) hle) hb

/-- Select a blocked member of every triple; the supplied source gate
    then excludes the entire row, including all the explicitly constructed
    terminal states. The statements are universally quantified in m,t,s. -/
theorem dense_excluded_terminal_band (Blocked : Nat→Prop)
    (run : Nat→Option HighLevelState)
    (choose : ∀ m t, 5≤m → t≤m → ∃ r, r≤2 ∧ Blocked (bandRow m t r))
    (exclude : ∀ n x y, 14<y → 2*(y.log2+1)≤x → Blocked y → run n≠some (.D x y))
    (m t : Nat) (hm : 5≤m) (ht : t≤m) :
    ∃ r, r≤2 ∧ Blocked (bandRow m t r) ∧
      (∀ n a d, a%2=0 → min a d=bandRow m t r → run n≠some (.D a d)) ∧
      (∀ s, s≤4*m →
        let q := bandRow m t r
        let a := q+5+2*m+2*s
        a%2=0 ∧ min a q=q ∧ highLevelNext (.D a q)=none) := by
  obtain ⟨r,hr,hb⟩ := choose m t hm ht
  refine ⟨r,hr,hb,excluded_odd_minimum Blocked run exclude _
    (bandRow_big m t r hm) (bandRow_parity m t r) hb,?_⟩
  intro s hs
  exact (many_odd_terminals m t r s hm ht hr hs).2

#print axioms many_odd_terminals
#print axioms band_pairs_injective
#print axioms dense_excluded_terminal_band
end BB6.Agent27FailureBudgetDecoder
