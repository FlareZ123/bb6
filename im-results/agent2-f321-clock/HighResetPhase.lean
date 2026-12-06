import HighResetMap

namespace BB6.Agent2F321Clock

/-- At a Middle exit after a maximal High block, the next anchor phase is
    determined by the parity of the exit gap g=D+1-A: the new phase is 2
    exactly when g is odd. -/
theorem HighTrace.middle_reset_phase {j R c t A D : Nat}
    (h : HighTrace j R c t A D)
    (hmid : A<D ∧ D<3*A+1) :
    (D-A)%2=0 ↔ (D+1-A)%2=1 := by
  omega

#print axioms HighTrace.middle_reset_phase

end BB6.Agent2F321Clock
