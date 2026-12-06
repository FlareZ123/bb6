import HighExitSelector

namespace BB6.Agent2F321Clock

/-- A maximal Far block followed by a Middle move resets to a small-second
    anchor whose first coordinate is an exact power-of-four expression. -/
theorem FarTrace.middle_reset_exact {j a d t A D : Nat}
    (h : FarTrace j a d t A D)
    (hmid : A<D ∧ D<3*A+1) :
    4*A+8=4^(j+1)*(a+2) := by
  have hA := h.closed.1
  calc
    4*A+8 = 4*(A+2) := by omega
    _ = 4*(4^j*(a+2)) := by rw [hA]
    _ = 4^(j+1)*(a+2) := by
      rw [Nat.pow_succ]
      ac_rfl

/-- Exact anchor parameter after a Far block followed by an Equal reset. -/
theorem FarTrace.equal_reset_exact {j a d t A D : Nat}
    (h : FarTrace j a d t A D) (heq : A=D) :
    2*A+4=2*(4^j*(a+2)) := by
  have hA := h.closed.1
  calc
    2*A+4 = 2*(A+2) := by omega
    _ = 2*(4^j*(a+2)) := by rw [hA]

/-- Complete first-exit selector after a maximal homogeneous Far block.
    The next source branch is terminal, Equal, High, or Middle. -/
theorem FarTrace.maximal_exit_selector {j a d t A D : Nat}
    (h : FarTrace j a d t A D)
    (hExit : A≥D ∨ D<3*A+1) :
    (A=D+1 ∧ A+2=4^j*(a+2)) ∨
    (A=D ∧ 2*A+4=2*(4^j*(a+2))) ∨
    (D+2≤A) ∨
    (A<D ∧ D<3*A+1 ∧ 4*A+8=4^(j+1)*(a+2)) := by
  by_cases hT : A=D+1
  · left
    exact ⟨hT,h.closed.1⟩
  · by_cases hE : A=D
    · right
      left
      exact ⟨hE,h.equal_reset_exact hE⟩
    · by_cases hH : D+2≤A
      · right
        right
        left
        exact hH
      · right
        right
        right
        have hA : A<D := by omega
        have hM : D<3*A+1 := by
          rcases hExit with hge | hmid
          · omega
          · exact hmid
        exact ⟨hA,hM,h.middle_reset_exact ⟨hA,hM⟩⟩

#print axioms FarTrace.middle_reset_exact
#print axioms FarTrace.equal_reset_exact
#print axioms FarTrace.maximal_exit_selector

end BB6.Agent2F321Clock
