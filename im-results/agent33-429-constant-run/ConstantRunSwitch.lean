import ConstantRunBase
import ConstantRunSame

namespace BB429ConstantRun

open PairKind

theorem no_constant_kind_zero (H : Nat → Int) (K : Nat → PairKind)
    (hstep : ∀ n, mult 0 * H (n + 1) = H n + shift (K n) 0)
    (hkind : ∀ n, K (n + 1) = flip (K n))
    (hsafe : ∀ n, 2 ≤ H n ∧ H n ≠ 4) : False := by
  have hE : ∀ n, K n = E → 16 * H (n + 2) = H n := by
    intro n hK
    have h1 := hstep n
    have h2 := hstep (n + 1)
    have hK1 : K (n + 1) = S := by rw [hkind n, hK]; rfl
    rw [hK] at h1
    rw [hK1] at h2
    simp [mult, shift] at h1 h2
    have hidx : n + 1 + 1 = n + 2 := by omega
    rw [hidx] at h2
    omega
  have hS : ∀ n, K n = S → 16 * H (n + 2) = H n + 60 := by
    intro n hK
    have h1 := hstep n
    have h2 := hstep (n + 1)
    have hK1 : K (n + 1) = E := by rw [hkind n, hK]; rfl
    rw [hK] at h1
    rw [hK1] at h2
    simp [mult, shift] at h1 h2
    have hidx : n + 1 + 1 = n + 2 := by omega
    rw [hidx] at h2
    omega
  have hflip2 : ∀ n, K (n + 2) = K n := by
    intro n
    calc
      K (n + 2) = flip (K (n + 1)) := hkind (n + 1)
      _ = flip (flip (K n)) := by rw [hkind n]
      _ = K n := by cases K n <;> rfl
  have hKeven : ∀ n, K (2 * n) = K 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hidx, hflip2 (2 * n), ih]
  have hM : (2 : Int) ≤ 16 := by decide
  cases hK0 : K 0 with
  | E =>
      let Z : Nat → Int := fun n => H (2 * n)
      have hZ : ∀ n, 16 * Z (n + 1) = Z n := by
        intro n
        have hk := hKeven n
        have hs := hE (2 * n) (by simpa [hK0] using hk)
        dsimp [Z]
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hidx]
        exact hs
      have hiter := iterated_contract Z hZ
      have hdiv : ∀ n : Nat, (16 : Int) ^ n ∣ Z 0 := by
        intro n
        refine ⟨Z n, ?_⟩
        exact (hiter n).symm
      have hz := int_dvd_pow_all_zero hM hdiv
      have hs := hsafe 0
      dsimp [Z] at hz
      omega
  | S =>
      let Z : Nat → Int := fun n => H (2 * n) - 4
      have hZ : ∀ n, 16 * Z (n + 1) = Z n := by
        intro n
        have hk := hKeven n
        have hs := hS (2 * n) (by simpa [hK0] using hk)
        dsimp [Z]
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hidx]
        omega
      have hiter := iterated_contract Z hZ
      have hdiv : ∀ n : Nat, (16 : Int) ^ n ∣ Z 0 := by
        intro n
        refine ⟨Z n, ?_⟩
        exact (hiter n).symm
      have hz := int_dvd_pow_all_zero hM hdiv
      have hs := hsafe 0
      dsimp [Z] at hz
      omega

theorem no_constant_kind_switch_large (m : Nat) (H : Nat → Int) (K : Nat → PairKind)
    (hm : 4 ≤ m)
    (hstep : ∀ n, mult m * H (n + 1) = H n + shift (K n) m)
    (hkind : ∀ n, K (n + 1) = flip (K n)) : False := by
  let M := mult m
  let AE := shift E m
  let AS := shift S m
  let P := M * M
  have hM : 2 ≤ M := by dsimp [M]; exact mult_ge_two m
  have hES : ∀ n, K n = E → M * M * H (n + 2) = H n + AE + M * AS := by
    intro n hk
    have h1 : M * H (n + 1) = H n + AE := by
      have hh := hstep n
      rw [hk] at hh
      simpa [M, AE] using hh
    have hk1 : K (n + 1) = S := by rw [hkind n, hk]; rfl
    have h2 : M * H (n + 2) = H (n + 1) + AS := by
      have hh := hstep (n + 1)
      rw [hk1] at hh
      simpa [M, AS] using hh
    calc
      M * M * H (n + 2) = M * (M * H (n + 2)) := by rw [Int.mul_assoc]
      _ = M * (H (n + 1) + AS) := by rw [h2]
      _ = M * H (n + 1) + M * AS := by rw [Int.mul_add]
      _ = H n + AE + M * AS := by rw [h1]
  have hSE : ∀ n, K n = S → M * M * H (n + 2) = H n + AS + M * AE := by
    intro n hk
    have h1 : M * H (n + 1) = H n + AS := by
      have hh := hstep n
      rw [hk] at hh
      simpa [M, AS] using hh
    have hk1 : K (n + 1) = E := by rw [hkind n, hk]; rfl
    have h2 : M * H (n + 2) = H (n + 1) + AE := by
      have hh := hstep (n + 1)
      rw [hk1] at hh
      simpa [M, AE] using hh
    calc
      M * M * H (n + 2) = M * (M * H (n + 2)) := by rw [Int.mul_assoc]
      _ = M * (H (n + 1) + AE) := by rw [h2]
      _ = M * H (n + 1) + M * AE := by rw [Int.mul_add]
      _ = H n + AS + M * AE := by rw [h1]
  have hflip2 : ∀ n, K (n + 2) = K n := by
    intro n
    calc
      K (n + 2) = flip (K (n + 1)) := hkind (n + 1)
      _ = flip (flip (K n)) := by rw [hkind n]
      _ = K n := by cases K n <;> rfl
  have hKeven : ∀ n, K (2 * n) = K 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        rw [hidx, hflip2 (2 * n), ih]
  have hP : 2 ≤ P := by
    dsimp [P]
    have hM0 : 0 ≤ M := by omega
    have hh := Int.mul_le_mul_of_nonneg_right hM hM0
    omega
  cases hK0 : K 0 with
  | E =>
      let C := AE + M * AS
      let H2 : Nat → Int := fun n => H (2 * n)
      let Z : Nat → Int := fun n => (P - 1) * H2 n - C
      have hrec : ∀ n, P * H2 (n + 1) = H2 n + C := by
        intro n
        have hk : K (2 * n) = E := by simpa [hK0] using hKeven n
        have hs := hES (2 * n) hk
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        change (M * M) * H (2 * (n + 1)) = H (2 * n) + C
        rw [hidx]
        simpa [C, P, Int.add_assoc] using hs
      have hZ : ∀ n, P * Z (n + 1) = Z n := by
        intro n
        dsimp [Z]
        exact defect_step H2 hrec n
      have hiter := iterated_contract Z hZ
      have hdiv : ∀ n : Nat, P ^ n ∣ Z 0 := by
        intro n
        refine ⟨Z n, ?_⟩
        exact (hiter n).symm
      have hzero := int_dvd_pow_all_zero hP hdiv
      have hCeq : C = (P - 1) * H 0 := by
        dsimp [Z, H2] at hzero
        omega
      have hCexpr : C = (P - 1) * (3 * (m : Int) - 6) +
          ((3 * (m : Int) + 2) + (3 * (m : Int) + 22) * M) := by
        let x : Int := 3 * (m : Int) + 2
        let y : Int := 3 * (m : Int) - 6
        have hxy : x - y = 8 := by dsimp [x, y]; omega
        have hplus : x + 20 = 3 * (m : Int) + 22 := by dsimp [x]; omega
        have halg := algebraE x y (mult m) hxy
        rw [hplus] at halg
        simpa [C, AE, AS, M, P, shift, x, y, Int.add_assoc] using halg
      have hrem : (3 * (m : Int) + 2) + (3 * (m : Int) + 22) * M < P - 1 := by
        simpa [P, M] using remainderES_lt m hm
      have hdivC : P - 1 ∣ C := by
        refine ⟨H 0, ?_⟩
        exact hCeq
      have hmod := Int.emod_eq_zero_of_dvd hdivC
      rw [hCexpr, Int.add_emod, Int.mul_emod] at hmod
      simp at hmod
      have hfac : 0 ≤ 3 * (m : Int) + 22 := by omega
      have hprod : 0 ≤ (3 * (m : Int) + 22) * M := Int.mul_nonneg hfac (by omega)
      have hrem0 : 0 ≤ (3 * (m : Int) + 2) + (3 * (m : Int) + 22) * M := by omega
      rw [Int.emod_eq_of_lt hrem0 hrem] at hmod
      omega
  | S =>
      let C := AS + M * AE
      let H2 : Nat → Int := fun n => H (2 * n)
      let Z : Nat → Int := fun n => (P - 1) * H2 n - C
      have hrec : ∀ n, P * H2 (n + 1) = H2 n + C := by
        intro n
        have hk : K (2 * n) = S := by simpa [hK0] using hKeven n
        have hs := hSE (2 * n) hk
        have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
        change (M * M) * H (2 * (n + 1)) = H (2 * n) + C
        rw [hidx]
        simpa [C, P, Int.add_assoc] using hs
      have hZ : ∀ n, P * Z (n + 1) = Z n := by
        intro n
        dsimp [Z]
        exact defect_step H2 hrec n
      have hiter := iterated_contract Z hZ
      have hdiv : ∀ n : Nat, P ^ n ∣ Z 0 := by
        intro n
        refine ⟨Z n, ?_⟩
        exact (hiter n).symm
      have hzero := int_dvd_pow_all_zero hP hdiv
      have hCeq : C = (P - 1) * H 0 := by
        dsimp [Z, H2] at hzero
        omega
      have hCexpr : C = (P - 1) * (3 * (m : Int) + 2) +
          ((3 * (m : Int) + 22) + (3 * (m : Int) + 2) * M) := by
        let x : Int := 3 * (m : Int) + 2
        let y : Int := 3 * (m : Int) - 6
        have hxy : y + 8 = x := by dsimp [x, y]; omega
        have hplus : x + 20 = 3 * (m : Int) + 22 := by dsimp [x]; omega
        have halg := algebraS x y (mult m) hxy
        rw [hplus] at halg
        simpa [C, AE, AS, M, P, shift, x, y, Int.add_assoc] using halg
      have hrem : (3 * (m : Int) + 22) + (3 * (m : Int) + 2) * M < P - 1 := by
        simpa [P, M] using remainderSE_lt m hm
      have hdivC : P - 1 ∣ C := by
        refine ⟨H 0, ?_⟩
        exact hCeq
      have hmod := Int.emod_eq_zero_of_dvd hdivC
      rw [hCexpr, Int.add_emod, Int.mul_emod] at hmod
      simp at hmod
      have hfac : 0 ≤ 3 * (m : Int) + 2 := by omega
      have hprod : 0 ≤ (3 * (m : Int) + 2) * M := Int.mul_nonneg hfac (by omega)
      have hrem0 : 0 ≤ (3 * (m : Int) + 22) + (3 * (m : Int) + 2) * M := by omega
      rw [Int.emod_eq_of_lt hrem0 hrem] at hmod
      omega

theorem no_constant_run_length (m : Nat) (H : Nat → Int) (K : Nat → PairKind)
    (hm : m % 2 = 0)
    (hstep : ∀ n, mult m * H (n + 1) = H n + shift (K n) m)
    (hkind : ∀ n,
      K (n + 1) = if m % 4 = 0 then flip (K n) else K n)
    (hsafe : ∀ n, 2 ≤ H n ∧ H n ≠ 4) : False := by
  have hmcase : m % 4 = 0 ∨ m % 4 = 2 := by omega
  rcases hmcase with h0 | h2
  · have hmzero : m = 0 ∨ 4 ≤ m := by omega
    rcases hmzero with hm0 | hm4
    · subst m
      exact no_constant_kind_zero H K hstep (by simpa using hkind) hsafe
    · have hflip : ∀ n, K (n + 1) = flip (K n) := by
        intro n
        simpa [h0] using hkind n
      exact no_constant_kind_switch_large m H K hm4 hstep hflip
  · have hsame : ∀ n, K (n + 1) = K n := by
      intro n
      simpa [h2] using hkind n
    have hK : ∀ n, K n = K 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [hsame n, ih]
    have hstep' : ∀ n, mult m * H (n + 1) = H n + shift (K 0) m := by
      intro n
      have hh := hstep n
      rw [hK n] at hh
      exact hh
    exact no_constant_kind_same m (K 0) H h2 hstep'

end BB429ConstantRun

#print axioms BB429ConstantRun.affine_run_bound
#print axioms BB429ConstantRun.no_constant_run_length
