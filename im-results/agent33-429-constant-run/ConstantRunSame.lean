import ConstantRunBase

namespace BB429ConstantRun

open PairKind

theorem no_constant_kind_same (m : Nat) (k : PairKind) (H : Nat → Int)
    (hm : m % 4 = 2)
    (hstep : ∀ n, mult m * H (n + 1) = H n + shift k m) : False := by
  let M := mult m
  let A := shift k m
  let Z : Nat → Int := fun n => (M - 1) * H n - A
  have hM : 2 ≤ M := by dsimp [M]; exact mult_ge_two m
  have hZ : ∀ n, M * Z (n + 1) = Z n := by
    intro n
    dsimp [Z, M, A]
    exact defect_step H (by simpa [M, A] using hstep) n
  have hiter := iterated_contract Z hZ
  have hdiv : ∀ n : Nat, M ^ n ∣ Z 0 := by
    intro n
    refine ⟨Z n, ?_⟩
    exact (hiter n).symm
  have hzero := int_dvd_pow_all_zero hM hdiv
  have hAeq : A = (M - 1) * H 0 := by
    dsimp [Z] at hzero
    omega
  have hmcase : m = 2 ∨ 6 ≤ m := by omega
  cases k with
  | E =>
      have hdecomp : A = (M - 1) * (3 * (m : Int) + 2) + (3 * (m : Int) + 10) := by
        dsimp [A, shift]
        have hM1 : mult m = (mult m - 1) + 1 := by omega
        have hdist := congrArg (fun x : Int => (3 * (m : Int) + 2) * x + 8) hM1
        rw [Int.mul_add] at hdist
        simp at hdist
        calc
          (3 * (m : Int) + 2) * mult m + 8 =
              (3 * (m : Int) + 2) * (mult m - 1) + (3 * (m : Int) + 2) + 8 :=
                congrArg (fun y : Int => y + 8) hdist
          _ = (M - 1) * (3 * (m : Int) + 2) + (3 * (m : Int) + 10) := by
                dsimp [M]
                rw [Int.mul_comm (3 * (m : Int) + 2) (mult m - 1)]
                omega
      have hmod : (3 * (m : Int) + 10) % (M - 1) = 0 := by
        have hh := congrArg (fun x : Int => x % (M - 1)) hAeq
        rw [hdecomp] at hh
        rw [Int.add_emod, Int.mul_emod] at hh
        simpa using hh
      rcases hmcase with hm2 | hm6
      · subst m
        simp [M, mult] at hmod
      · have hlinNat : 2 * (3 * m + 22) ≤ 2 ^ (m + 2) := by
          have haux : ∀ n : Nat, 2 * (3 * (n + 5) + 22) ≤ 2 ^ ((n + 5) + 2) := by
            intro n
            induction n with
            | zero => decide
            | succ n ih =>
                have hp : 2 ^ ((n + 5) + 3) = 2 ^ ((n + 5) + 2) * 2 := by
                  rw [Nat.pow_succ]
                have hgrow : 3 * ((n + 1) + 5) + 22 ≤ 2 * (3 * (n + 5) + 22) := by omega
                calc
                  2 * (3 * ((n + 1) + 5) + 22) ≤
                      2 * (2 * (3 * (n + 5) + 22)) := Nat.mul_le_mul_left 2 hgrow
                  _ ≤ 2 * (2 ^ ((n + 5) + 2)) := Nat.mul_le_mul_left 2 ih
                  _ = 2 ^ ((n + 1 + 5) + 2) := by rw [hp]; omega
          have h := haux (m - 5)
          have hmEq : m - 5 + 5 = m := by omega
          simpa [hmEq] using h
        have hlin : 2 * (3 * (m : Int) + 22) ≤ M := by
          have hc := Int.ofNat_le.mpr hlinNat
          simpa [M, mult] using hc
        have hM4 : 4 ≤ M := by
          have h2 : 2 ≤ M := by dsimp [M]; exact mult_ge_two m
          have hM' : 4 ≤ (2 : Int) ^ (m + 2) := by
            have hn : 4 ≤ 2 ^ (m + 2) := by
              have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m + 2)
              simpa using h
            exact Int.ofNat_le.mpr hn
          simpa [M, mult] using hM'
        have hrempos : 0 < 3 * (m : Int) + 10 := by omega
        have hrem2 : 2 * (3 * (m : Int) + 10) ≤ M := by omega
        have hremLt : 3 * (m : Int) + 10 < M - 1 := by omega
        rw [Int.emod_eq_of_lt (by omega) hremLt] at hmod
        omega
  | S =>
      have hdecomp : A = (M - 1) * (3 * (m : Int) - 6) + (3 * (m : Int) + 14) := by
        dsimp [A, shift]
        have hM1 : mult m = (mult m - 1) + 1 := by omega
        have hdist := congrArg (fun x : Int => (3 * (m : Int) - 6) * x + 20) hM1
        rw [Int.mul_add] at hdist
        simp at hdist
        calc
          (3 * (m : Int) - 6) * mult m + 20 =
              (3 * (m : Int) - 6) * (mult m - 1) + (3 * (m : Int) - 6) + 20 :=
                congrArg (fun y : Int => y + 20) hdist
          _ = (M - 1) * (3 * (m : Int) - 6) + (3 * (m : Int) + 14) := by
                dsimp [M]
                rw [Int.mul_comm (3 * (m : Int) - 6) (mult m - 1)]
                omega
      have hmod : (3 * (m : Int) + 14) % (M - 1) = 0 := by
        have hh := congrArg (fun x : Int => x % (M - 1)) hAeq
        rw [hdecomp] at hh
        rw [Int.add_emod, Int.mul_emod] at hh
        simpa using hh
      rcases hmcase with hm2 | hm6
      · subst m
        simp [M, mult] at hmod
      · have hlinNat : 2 * (3 * m + 22) ≤ 2 ^ (m + 2) := by
          have haux : ∀ n : Nat, 2 * (3 * (n + 5) + 22) ≤ 2 ^ ((n + 5) + 2) := by
            intro n
            induction n with
            | zero => decide
            | succ n ih =>
                have hp : 2 ^ ((n + 5) + 3) = 2 ^ ((n + 5) + 2) * 2 := by
                  rw [Nat.pow_succ]
                have hgrow : 3 * ((n + 1) + 5) + 22 ≤ 2 * (3 * (n + 5) + 22) := by omega
                calc
                  2 * (3 * ((n + 1) + 5) + 22) ≤
                      2 * (2 * (3 * (n + 5) + 22)) := Nat.mul_le_mul_left 2 hgrow
                  _ ≤ 2 * (2 ^ ((n + 5) + 2)) := Nat.mul_le_mul_left 2 ih
                  _ = 2 ^ ((n + 1 + 5) + 2) := by rw [hp]; omega
          have h := haux (m - 5)
          have hmEq : m - 5 + 5 = m := by omega
          simpa [hmEq] using h
        have hlin : 2 * (3 * (m : Int) + 22) ≤ M := by
          have hc := Int.ofNat_le.mpr hlinNat
          simpa [M, mult] using hc
        have hM4 : 4 ≤ M := by
          have hn : 4 ≤ 2 ^ (m + 2) := by
            have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m + 2)
            simpa using h
          have hc := Int.ofNat_le.mpr hn
          simpa [M, mult] using hc
        have hrempos : 0 < 3 * (m : Int) + 14 := by omega
        have hrem2 : 2 * (3 * (m : Int) + 14) ≤ M := by omega
        have hremLt : 3 * (m : Int) + 14 < M - 1 := by omega
        rw [Int.emod_eq_of_lt (by omega) hremLt] at hmod
        omega

end BB429ConstantRun
