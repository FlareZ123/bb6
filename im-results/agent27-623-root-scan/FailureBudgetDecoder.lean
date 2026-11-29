import FlatDrainChargeSource

namespace BB6.Agent27FailureBudgetDecoder
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
open BB6.Agent49FlatDrainSource

/-- All failing initial first-counter budgets for the given block count.
    No upper bound on the budget or block count is assumed. -/
def failureBudgets (b : Nat) : List Nat :=
  if b=0 then []
  else if b%3=0 then
    (failureBudgets (b/3-1)).filterMap fun a => if a=0 then none else some (a-1)
  else if b%3=1 then 0 :: (failureBudgets (b/3)).map Nat.succ
  else
    let positive := (failureBudgets (b/3+1)).map Nat.succ
    if 0 ∈ failureBudgets (b/3) then 0 :: positive else positive
termination_by b
decreasing_by all_goals omega

private theorem mem_lower (l : List Nat) (a : Nat) :
    a ∈ l.filterMap (fun x => if x=0 then none else some (x-1)) ↔ a+1 ∈ l := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,h⟩
    by_cases hz : x=0
    · simp [hz] at h
    · simp [hz] at h
      have he : x=a+1 := by omega
      simpa [he] using hx
  · intro h
    exact ⟨a+1,h,by simp⟩

private theorem mem_raise (l : List Nat) (a : Nat) :
    a ∈ l.map Nat.succ ↔ a≠0 ∧ a-1 ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    have ha : a≠0 := by omega
    have hh : x=a-1 := by omega
    exact ⟨ha,hh ▸ hx⟩
  · rintro ⟨ha,h⟩
    exact ⟨a-1,h,by omega⟩

/-- Complete drain failure decoder, including the zero-budget residue-two
    branch. The third counter is unrestricted. -/
theorem mem_iff_flat_none (b : Nat) : ∀ a d : Nat,
    a ∈ failureBudgets b ↔ flatB a b d = none := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a d
    rw [failureBudgets,flatB]
    by_cases hb : b=0
    · simp [hb]
    · simp only [if_neg hb]
      by_cases h0 : b%3=0
      · simp only [if_pos h0,mem_lower]
        exact ih (b/3-1) (by omega) (a+1) (d+2*b+3)
      · simp only [if_neg h0]
        by_cases h1 : b%3=1
        · simp only [if_pos h1,List.mem_cons,mem_raise]
          by_cases ha : a=0
          · simp [ha]
          · simp [ha]
            exact ih (b/3) (by omega) (a-1) (d+2*b+5)
        · simp only [if_neg h1]
          have hq := ih (b/3) (by omega) 0 (d+2*b+3)
          have hp := ih (b/3+1) (by omega) (a-1) (d+2*b+1)
          by_cases ha : a=0
          · subst a
            by_cases hz : 0 ∈ failureBudgets (b/3)
            · simpa [hz] using hq
            · simpa [hz,mem_raise] using hq
          · by_cases hz : 0 ∈ failureBudgets (b/3)
            · simpa [ha,hz,mem_raise] using hp
            · simpa [ha,hz,mem_raise] using hp

theorem mem_iff_drain_none (b a d : Nat) :
    a ∈ failureBudgets b ↔ drainB a b d = none := by
  rw [←flatB_eq_drainB b a d]
  exact mem_iff_flat_none b a d

/-- Every possible recursive decoder call contracts with an additive error
    in [-1,3] in the relation b = 3*c + error. -/
def Child (b c : Nat) : Prop := b≠0 ∧ b≤3*c+3 ∧ 3*c≤b+1

inductive Desc : Nat → Nat → Nat → Prop where
  | zero (b : Nat) : Desc 0 b b
  | step {k b c d : Nat} : Desc k b c → Child c d → Desc (k+1) b d

theorem child_contract {b c : Nat} (h : Child b c) : c<b := by
  unfold Child at h
  omega

theorem child_width {b b' c c' : Nat} (h : b≤b'+1 ∧ b'≤b+1)
    (hc : Child b c) (hc' : Child b' c') : c≤c'+1 ∧ c'≤c+1 := by
  unfold Child at hc hc'
  omega

/-- At every recursion level there are at most two consecutive distinct
    block counts, even when both zero- and positive-budget calls branch. -/
theorem desc_width {k b c c' : Nat} (h : Desc k b c) (h' : Desc k b c') :
    c≤c'+1 ∧ c'≤c+1 := by
  induction h generalizing c' with
  | zero b => cases h'; omega
  | step h hc ih =>
    cases h' with
    | step h' hc' => exact child_width (ih h') hc hc'

/-- Half-power depth decreases by one for each nonzero recursive call. -/
theorem child_depth {b c k : Nat} (h : Child b c) (hb : 2*b≤3^(k+1)) :
    2*c≤3^k := by
  unfold Child at h
  rw [Nat.pow_succ] at hb
  omega

theorem desc_depth {k b c : Nat} (h : Desc k b c) : ∀ n,
    2*b≤3^(n+k) → 2*c≤3^n := by
  induction h with
  | zero b => intro n hb; simpa using hb
  | @step k b c d h hc ih =>
    intro n hb
    have hpow : n+(k+1)=(n+1)+k := by omega
    rw [hpow] at hb
    exact child_depth hc (ih (n+1) hb)

theorem desc_at_depth_zero {k b c : Nat} (h : Desc k b c)
    (hb : 2*b≤3^k) : c=0 := by
  have hh := desc_depth h 0 (by simpa using hb)
  simp at hh
  omega

/-- No missing larger budget: the output list is confined to the same
    half-power depth that bounds the dependency DAG. -/
theorem failure_budget_lt_depth (ell : Nat) : ∀ b a : Nat,
    2*b≤3^ell → a ∈ failureBudgets b → a<ell := by
  induction ell with
  | zero =>
    intro b a hb h
    have hz : b=0 := by simp at hb; omega
    subst b
    rw [failureBudgets] at h
    simp at h
  | succ n ih =>
    intro b a hb h
    rw [failureBudgets] at h
    by_cases hz : b=0
    · simp [hz] at h
    · simp only [if_neg hz] at h
      by_cases h0 : b%3=0
      · simp only [if_pos h0,mem_lower] at h
        have hc : Child b (b/3-1) := by unfold Child; omega
        have hh := ih (b/3-1) (a+1) (child_depth hc hb) h
        omega
      · simp only [if_neg h0] at h
        by_cases h1 : b%3=1
        · simp only [if_pos h1,List.mem_cons,mem_raise] at h
          rcases h with h | ⟨ha,h⟩
          · omega
          · have hc : Child b (b/3) := by unfold Child; omega
            have hh := ih (b/3) (a-1) (child_depth hc hb) h
            omega
        · simp only [if_neg h1] at h
          have hc : Child b (b/3+1) := by unfold Child; omega
          by_cases hz' : 0 ∈ failureBudgets (b/3)
          · simp only [if_pos hz',List.mem_cons,mem_raise] at h
            rcases h with h | ⟨ha,h⟩
            · omega
            · have hh := ih (b/3+1) (a-1) (child_depth hc hb) h
              omega
          · simp only [if_neg hz',mem_raise] at h
            obtain ⟨ha,h⟩ := h
            have hh := ih (b/3+1) (a-1) (child_depth hc hb) h
            omega

/-- A non-monotone matching-parity row: testing only the first failed
    budget cannot decide an arbitrary block count. -/
theorem nonmonotone_matching_parity : failureBudgets 38 = [1,2,3] := by
  have h0 : failureBudgets 0 = [] := by rw [failureBudgets]; simp
  have h1 : failureBudgets 1 = [0] := by rw [failureBudgets]; simp [h0]
  have h3 : failureBudgets 3 = [] := by rw [failureBudgets]; simp [h0]
  have h4 : failureBudgets 4 = [0,1] := by rw [failureBudgets]; simp [h1]
  have h12 : failureBudgets 12 = [] := by rw [failureBudgets]; simp [h3]
  have h13 : failureBudgets 13 = [0,1,2] := by rw [failureBudgets]; simp [h4]
  rw [failureBudgets]
  simp [h12,h13]

open BB6.Agent27FlatDrainChargeSource

/-- Exact source terminal test, including all axis and off-cone cases. -/
def terminalTest (a d : Nat) : Bool :=
  if a=0 then
    if d%2=1 then (failureBudgets 2).contains (d+1) else false
  else if d%2=1 ∧ a≥d+5 then (failureBudgets (d+3)).contains (a-d-5)
  else if d%2=0 ∧ a≥d+3 then (failureBudgets (d+2)).contains (a-d-2)
  else if a%2=1 then true
  else if a=d+2 then (failureBudgets a).contains 0
  else if d%2=1 then (failureBudgets (a-1)).contains (d+4-a)
  else (failureBudgets (a+1)).contains (d+1-a)

theorem terminalTest_iff (a d : Nat) :
    terminalTest a d = true ↔ highLevelNext (.D a d)=none := by
  rw [terminalTest,highLevelNext]
  by_cases h0 : a=0
  · simp only [if_pos h0]
    by_cases h1 : d%2=1
    · simp [h1,List.contains_iff_mem]
      exact mem_iff_drain_none _ _ _
    · simp [h1]
  · simp only [if_neg h0]
    by_cases h1 : d%2=1 ∧ a≥d+5
    · have hgap : d+4<a := by omega
      simp [h1,hgap,List.contains_iff_mem]
      exact mem_iff_drain_none _ _ _
    · simp only [if_neg h1]
      by_cases h2 : d%2=0 ∧ a≥d+3
      · have hgap : d+2<a := by omega
        simp [h2,hgap,List.contains_iff_mem]
        exact mem_iff_drain_none _ _ _
      · simp only [if_neg h2]
        by_cases h3 : a%2=1
        · simp [h3]
        · simp only [if_neg h3]
          by_cases h4 : a=d+2
          · simp [h4,List.contains_iff_mem]
            exact mem_iff_drain_none _ _ _
          · simp only [if_neg h4]
            by_cases h5 : d%2=1
            · simp [h5,List.contains_iff_mem]
              exact mem_iff_drain_none _ _ _
            · simp only [if_neg h5]
              rw [←full_bundle]
              simp [List.contains_iff_mem]
              exact mem_iff_drain_none _ _ _

/-- Four exact inverse budget rays and five exceptional near-diagonal
    points suffice at each fixed minimum counter q. -/
def terminalCandidates (q : Nat) : List (Nat × Nat) :=
  (failureBudgets (q+3)).map (fun A => (q+5+A,q)) ++
  (failureBudgets (q+2)).map (fun A => (q+2+A,q)) ++
  (failureBudgets (q-1)).map (fun A => (q,q+A-4)) ++
  (failureBudgets (q+1)).map (fun A => (q,q+A-1)) ++
  [(q,q),(q+1,q),(q+2,q),(q+3,q),(q+4,q)]

def terminalRow (q : Nat) : List (Nat × Nat) :=
  (terminalCandidates q).filter fun p =>
    p.1%2==0 && min p.1 p.2==q && terminalTest p.1 p.2

private theorem axis_not_terminal (d : Nat) : highLevelNext (.D 0 d) ≠ none := by
  have h0 : failureBudgets 0 = [] := by rw [failureBudgets]; simp
  have h1 : failureBudgets 1 = [0] := by rw [failureBudgets]; simp [h0]
  have h2 : failureBudgets 2 = [1] := by rw [failureBudgets]; simp [h0,h1]
  intro h
  have ht := (terminalTest_iff 0 d).2 h
  by_cases hd : d%2=1
  · simp [terminalTest,hd,h2] at ht
    omega
  · simp [terminalTest,hd] at ht

/-- Exact all-even-first-counter terminal row at every minimum q. No
    gap cutoff, cone condition, or bound on q appears in the statement. -/
theorem mem_terminalRow_iff (q a d : Nat) :
    (a,d) ∈ terminalRow q ↔
      a%2=0 ∧ min a d=q ∧ highLevelNext (.D a d)=none := by
  simp only [terminalRow,List.mem_filter,Bool.and_eq_true,beq_iff_eq,terminalTest_iff]
  constructor
  · rintro ⟨_,⟨ha,hq⟩,ht⟩
    exact ⟨ha,hq,ht⟩
  · rintro ⟨ha,hq,ht⟩
    refine ⟨?_,⟨ha,hq⟩,ht⟩
    have haz : a≠0 := by intro hh; subst a; exact axis_not_terminal d ht
    have htest := (terminalTest_iff a d).2 ht
    unfold terminalCandidates
    by_cases hleft : d≤a
    · have hdq : d=q := by simpa [Nat.min_eq_right hleft] using hq
      rw [←hdq]
      by_cases ho : d%2=1 ∧ a≥d+5
      · have hgap : d+4<a := by omega
        have hf : a-d-5 ∈ failureBudgets (d+3) := by
          simpa [terminalTest,haz,ho,hgap,List.contains_iff_mem] using htest
        simp only [List.mem_append,List.mem_map]
        left; left; left; left
        exact ⟨a-d-5,hf,by congr 1 <;> omega⟩
      · by_cases he : d%2=0 ∧ a≥d+3
        · have hgap : d+2<a := by omega
          have hf : a-d-2 ∈ failureBudgets (d+2) := by
            simpa [terminalTest,haz,ho,he,hgap,List.contains_iff_mem] using htest
          simp only [List.mem_append,List.mem_map]
          left; left; left; right
          exact ⟨a-d-2,hf,by congr 1 <;> omega⟩
        · have hnear : a≤d+4 := by omega
          simp only [List.mem_append]
          right
          simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true]
          omega
    · have haq : a=q := by simpa [Nat.min_eq_left (by omega : a≤d)] using hq
      rw [←haq]
      have h1 : ¬(d%2=1 ∧ a≥d+5) := by omega
      have h2 : ¬(d%2=0 ∧ a≥d+3) := by omega
      have h3 : a%2≠1 := by omega
      have h4 : a≠d+2 := by omega
      by_cases ho : d%2=1
      · have hf : d+4-a ∈ failureBudgets (a-1) := by
          simpa only [terminalTest,if_neg haz,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_pos ho,List.contains_iff_mem] using htest
        simp only [List.mem_append,List.mem_map]
        left; left; right
        exact ⟨d+4-a,hf,by congr 1 <;> omega⟩
      · have hf : d+1-a ∈ failureBudgets (a+1) := by
          simpa only [terminalTest,if_neg haz,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg ho,List.contains_iff_mem] using htest
        simp only [List.mem_append,List.mem_map]
        left; right
        exact ⟨d+1-a,hf,by congr 1 <;> omega⟩

#print axioms terminalTest_iff
#print axioms mem_terminalRow_iff
#print axioms failure_budget_lt_depth
#print axioms nonmonotone_matching_parity
#print axioms mem_iff_flat_none
#print axioms mem_iff_drain_none
#print axioms desc_width
#print axioms desc_at_depth_zero

/-- The decoder emits at most one budget per available ternary depth,
    even before removing duplicates or checking the original source. -/
theorem failureBudgets_length_le_depth (ell : Nat) : ∀ b : Nat,
    2*b≤3^ell → (failureBudgets b).length≤ell := by
  induction ell with
  | zero =>
    intro b hb
    have h : b=0 := by simp at hb; omega
    subst b
    rw [failureBudgets]
    simp
  | succ k ih =>
    intro b hb
    rw [failureBudgets]
    by_cases hz : b=0
    · simp [hz]
    · simp only [if_neg hz]
      by_cases h0 : b%3=0
      · simp only [if_pos h0]
        have hc : Child b (b/3-1) := by unfold Child; omega
        have hlen := ih (b/3-1) (child_depth hc hb)
        have hfilter := List.length_filterMap_le
          (fun a : Nat => if a=0 then none else some (a-1)) (failureBudgets (b/3-1))
        omega
      · simp only [if_neg h0]
        by_cases h1 : b%3=1
        · simp only [if_pos h1,List.length_cons,List.length_map]
          have hc : Child b (b/3) := by unfold Child; omega
          have hh := ih (b/3) (child_depth hc hb)
          omega
        · simp only [if_neg h1]
          have hc : Child b (b/3+1) := by unfold Child; omega
          have hh := ih (b/3+1) (child_depth hc hb)
          split <;> simp only [List.length_cons,List.length_map] <;> omega

theorem terminalCandidates_length_le (q ell : Nat) (h : 2*(q+3)≤3^ell) :
    (terminalCandidates q).length≤4*ell+5 := by
  have h1 := failureBudgets_length_le_depth ell (q+3) h
  have h2 := failureBudgets_length_le_depth ell (q+2) (by omega)
  have h3 := failureBudgets_length_le_depth ell (q-1) (by omega)
  have h4 := failureBudgets_length_le_depth ell (q+1) (by omega)
  simp only [terminalCandidates,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem terminalRow_length_le (q ell : Nat) (h : 2*(q+3)≤3^ell) :
    (terminalRow q).length≤4*ell+5 := by
  exact Nat.le_trans (List.length_filter_le _ _) (terminalCandidates_length_le q ell h)

#print axioms failureBudgets_length_le_depth
#print axioms terminalCandidates_length_le
#print axioms terminalRow_length_le

end BB6.Agent27FailureBudgetDecoder
