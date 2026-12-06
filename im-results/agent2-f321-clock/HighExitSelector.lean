import HighResetMap

namespace BB6.Agent2F321Clock

/-- Exact anchor parameter after a high block followed by an equal reset. -/
theorem HighTrace.equal_reset_exact {j R c t A D : Nat}
    (h : HighTrace j R c t A D) (heq : A=D) :
    R+1+c+5+j=2^(j+1)*(c+3) ∧
    2*A+4+2=2^(j+1)*(c+3) := by
  have hgap := h.exit_gap (by omega)
  have hp : 2^(j+1)*(c+3)=2*(D+3) := by
    have hD := h.closed.1
    calc
      2^(j+1)*(c+3) = 2*(2^j*(c+3)) := by
        rw [Nat.pow_succ]
        ac_rfl
      _ = 2*(D+3) := by rw [hD]
  constructor
  · simpa [heq] using hgap
  · rw [hp]
    omega

/-- Complete first-exit selector after a maximal homogeneous high block.
    The four alternatives are terminal, Equal, Far, and Middle, with their
    exact reset/exit equations. -/
theorem HighTrace.maximal_exit_selector {j R c t A D : Nat}
    (h : HighTrace j R c t A D) (hExit : A≤D+1) :
    (A=D+1 ∧ R+c+5+j=2^(j+1)*(c+3)) ∨
    (A=D ∧ 2*A+4+2=2^(j+1)*(c+3)) ∨
    (A<D ∧ 3*A+1≤D ∧
      (D-3*A)+2^(j+1)*(c+3)=3*(D+1-A)+3) ∨
    (A<D ∧ D<3*A+1 ∧
      4*A+6+4*(D+1-A)+2=2^(j+2)*(c+3)) := by
  by_cases hT : A=D+1
  · left
    exact ⟨hT,by simpa [hT] using h.terminal_anchor_exact⟩
  · by_cases hE : A=D
    · right
      left
      exact ⟨hE,(h.equal_reset_exact hE).2⟩
    · have hA : A<D := by omega
      by_cases hF : 3*A+1≤D
      · right
        right
        left
        exact ⟨hA,hF,(h.far_exit_exact hF).1⟩
      · right
        right
        right
        have hmid : A<D ∧ D<3*A+1 := ⟨hA,by omega⟩
        exact ⟨hA,by omega,(h.middle_reset_exact hmid).1⟩

#print axioms HighTrace.equal_reset_exact
#print axioms HighTrace.maximal_exit_selector

end BB6.Agent2F321Clock
