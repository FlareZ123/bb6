import Lean

namespace BB6.Agent37I9GrowthInvariant

/-- The model's expansion potential for an integer parameter and a binary
suffix. The offset 48 is chosen so the authentic I9 seed enters the positive
region after two first-return steps. -/
def potential (n suffixLength : Nat) : Int :=
  (n : Int) - 4 * (suffixLength : Int) - 48

/-- Conditional expansion lemma for the I9 first-return recurrence.

If a successful branch has n' = 8*((n-d)/3)+c, with d≤4 and c≥0,
and the suffix grows by at most eight symbols, then the potential at least
doubles. The machine-specific obligation is to prove the suffix-length bound
for the firstExit/eStep implementation. -/
theorem potential_doubles
    (n n' suffixLength suffixLength' d c : Nat)
    (hd : d ≤ 4)
    (hnd : d ≤ n)
    (hstep : 3 * n' = 8 * (n - d) + 3 * c)
    (hsuffix : suffixLength' ≤ suffixLength + 8) :
    potential n' suffixLength' ≥ 2 * potential n suffixLength := by
  unfold potential
  omega

/-- The first two exact I9 first-return states are (9,ε), (27,ε), (75,ε).
This is the positive-potential entry point for the conditional invariant. -/
theorem seed9_potential_after_two : potential 75 0 = 27 := by
  norm_num [potential]

#print axioms potential_doubles
#print axioms seed9_potential_after_two

end BB6.Agent37I9GrowthInvariant
