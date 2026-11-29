import FailureBudgetDecoder

namespace BB6.Agent27TerminalGapEnvelope

open BB6.Agent27FailureBudgetDecoder

/-- Absolute separation of the two high-level counters. -/
def gap (a d : Nat) : Nat := if a ≤ d then d-a else a-d

/-- Every exact terminal state lies in a logarithmic-width strip around the
diagonal. The scale hypothesis is only 2(q+3) ≤ 3^ell; no cone or
asymptotic assumption is imposed. -/
theorem terminal_gap_bound (q ell a d : Nat)
    (hscale : 2*(q+3) ≤ 3^ell)
    (hrow : (a,d) ∈ terminalRow q) :
    gap a d ≤ ell+5 := by
  have hmin := (mem_terminalRow_iff q a d).mp hrow |>.2.1
  have hcand : (a,d) ∈ terminalCandidates q := (List.mem_filter.mp hrow).1
  simp only [terminalCandidates, List.mem_append, List.mem_map,
    List.mem_cons, List.not_mem_nil] at hcand
  rcases hcand with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rcases h1 with ⟨A,hA,hpair⟩
    cases hpair
    have hA' := failure_budget_lt_depth ell (q+3) A (by omega) hA
    simp [gap]
    omega
  · rcases h2 with ⟨A,hA,hpair⟩
    cases hpair
    have hA' := failure_budget_lt_depth ell (q+2) A (by omega) hA
    simp [gap]
    omega
  · rcases h3 with ⟨A,hA,hpair⟩
    cases hpair
    have hA' := failure_budget_lt_depth ell (q-1) A (by omega) hA
    have hqle : q ≤ q+A-4 := by omega
    simp [gap, hqle]
    omega
  · rcases h4 with ⟨A,hA,hpair⟩
    cases hpair
    have hA' := failure_budget_lt_depth ell (q+1) A (by omega) hA
    have hqle : q ≤ q+A-1 := by omega
    simp [gap, hqle]
    omega
  · simp [gap]
  · simp [gap]
  · simp [gap]
  · simp [gap]
  · simp [gap]

/-- An even-first-counter state whose gap exceeds the logarithmic terminal
strip cannot halt on the next high-level transition. -/
theorem highLevelNext_ne_none_of_gap (a d ell : Nat)
    (heven : a%2=0)
    (hscale : 2*(min a d+3) ≤ 3^ell)
    (hgap : ell+5 < gap a d) :
    highLevelNext (.D a d) ≠ none := by
  intro hhalt
  let q := min a d
  have hrow : (a,d) ∈ terminalRow q :=
    (mem_terminalRow_iff q a d).2 ⟨heven, rfl, hhalt⟩
  have hbound := terminal_gap_bound q ell a d (by simpa [q] using hscale) hrow
  dsimp [q] at hbound
  omega

#print axioms terminal_gap_bound
#print axioms highLevelNext_ne_none_of_gap

end BB6.Agent27TerminalGapEnvelope
