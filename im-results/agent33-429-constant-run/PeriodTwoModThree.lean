import ConstantRunBase

namespace BB429ConstantRun

/-!
If an affine integer sequence obeys P*D_(n+1)=D_n+C for every n, with P >= 2,
then its affine defect is divisible by every power of P and must vanish.
If additionally P ≡ 1 (mod 3), this forces C ≡ 0 (mod 3). This is the
formal arithmetic core of the proposed period-two mod-3 obstruction.
-/

theorem no_affine_integer_run_of_mod_three {P C : Int} (hP : 2 ≤ P)
    (hPmod : P % 3 = 1) (hCmod : C % 3 ≠ 0)
    (D : Nat → Int)
    (hstep : ∀ n, P * D (n + 1) = D n + C) : False := by
  let Z : Nat → Int := fun n => (P - 1) * D n - C
  have hZ : ∀ n, P * Z (n + 1) = Z n := by
    intro n
    exact defect_step D hstep n
  have hiter := iterated_contract Z hZ
  have hdiv : ∀ n : Nat, P ^ n ∣ Z 0 := by
    intro n
    refine ⟨Z n, ?_⟩
    exact (hiter n).symm
  have hzero := int_dvd_pow_all_zero hP hdiv
  have hCeq : C = (P - 1) * D 0 := by
    dsimp [Z] at hzero
    omega
  have hmod := congrArg (fun x : Int => x % 3) hCeq
  rw [Int.mul_emod, Int.sub_emod, hPmod] at hmod
  simp at hmod
  exact hCmod hmod

end BB429ConstantRun

#print axioms BB429ConstantRun.no_affine_integer_run_of_mod_three
