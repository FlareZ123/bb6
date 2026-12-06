import ClockBulk

namespace BB6.Agent2F321Clock

/-- The diagonal-coordinate counter after a homogeneous high block is
    exactly a power-of-two multiple of its incoming value. -/
private theorem HighTrace.twiceCounter {j R c t A D : Nat}
    (h : HighTrace j R c t A D) :
    2^(j+1)*(c+3)=2*(D+3) := by
  have hD := h.closed.1
  calc
    2^(j+1)*(c+3) = 2*(2^j*(c+3)) := by
      rw [Nat.pow_succ]
      ac_rfl
    _ = 2*(D+3) := by rw [hD]

private theorem HighTrace.fourTimesCounter {j R c t A D : Nat}
    (h : HighTrace j R c t A D) :
    2^(j+2)*(c+3)=4*(D+3) := by
  have hp := h.twiceCounter
  calc
    2^(j+2)*(c+3) = 2*(2^(j+1)*(c+3)) := by
      rw [Nat.pow_succ]
      ac_rfl
    _ = 2*(2*(D+3)) := by rw [hp]
    _ = 4*(D+3) := by omega

/-- The exit gap of a high block is the exact distance from its incoming
    anchor parameter to the terminal high-block threshold.  Gap zero is
    precisely the diagonal halt; positive gap is the nonterminal exit. -/
theorem HighTrace.exit_gap {j R c t A D : Nat}
    (h : HighTrace j R c t A D) (hAD : A≤D+1) :
    R+(D+1-A)+c+5+j=2^(j+1)*(c+3) := by
  obtain ⟨_,hS,_⟩ := h.closed
  have hp := h.twiceCounter
  omega

/-- A high-only block reaches the diagonal halt exactly at the explicit
    anchor value R = 2^(j+1)(c+3)-c-5-j. -/
theorem HighTrace.terminal_anchor_exact {j R c t D : Nat}
    (h : HighTrace j R c t (D+1) D) :
    R+c+5+j=2^(j+1)*(c+3) := by
  have hg := h.exit_gap (by omega)
  omega

/-- At a middle exit, the high-block gap lies in the lower third of the
    available diagonal scale.  This is the exact middle/far boundary in
    the one-dimensional gap coordinate. -/
theorem HighTrace.middle_gap_bounds {j R c t A D : Nat}
    (h : HighTrace j R c t A D)
    (hmid : A<D ∧ D<3*A+1) :
    2≤D+1-A ∧ 3*(D+1-A)<2^(j+1)*(c+3)-2 := by
  have hp := h.twiceCounter
  constructor
  · omega
  · rw [hp]
    omega

/-- Exact reset-to-reset formula for a homogeneous high block followed by
    a middle move.  If gap = D+1-A, the next anchor is 4*A+6 and its phase
    is selected by gap-1 = D-A. -/
theorem HighTrace.middle_reset_exact {j R c t A D : Nat}
    (h : HighTrace j R c t A D)
    (hmid : A<D ∧ D<3*A+1) :
    4*A+6+4*(D+1-A)+2=2^(j+2)*(c+3) ∧
    3*(D+1-A)<2^(j+1)*(c+3)-2 := by
  have hp := h.fourTimesCounter
  have hcalc : 4*A+6+4*(D+1-A)+2=4*(D+3) := by omega
  exact ⟨hcalc.trans hp.symm,(h.middle_gap_bounds hmid).2⟩

/-- Exact far-exit formula after a homogeneous high block.  The same gap
    coordinate decides the middle/far split without a truncated quotient. -/
theorem HighTrace.far_exit_exact {j R c t A D : Nat}
    (h : HighTrace j R c t A D)
    (hfar : 3*A+1≤D) :
    (D-3*A)+2^(j+1)*(c+3)=3*(D+1-A)+3 ∧
    3*(D+1-A)≥2^(j+1)*(c+3)-2 := by
  have hp := h.twiceCounter
  constructor
  · rw [hp]
    omega
  · rw [hp]
    omega

#print axioms HighTrace.exit_gap
#print axioms HighTrace.terminal_anchor_exact
#print axioms HighTrace.middle_gap_bounds
#print axioms HighTrace.middle_reset_exact
#print axioms HighTrace.far_exit_exact

end BB6.Agent2F321Clock
