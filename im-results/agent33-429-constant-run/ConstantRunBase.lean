import Lean

/-!
# Constant even-run obstruction for the signed #429 macro path

This file formalizes the arithmetic core of the constant-run obstruction.
The hstep hypothesis is the exact macro-defect recurrence extracted from
ef_macro_defect_components and sf_macro_defect_components in
im-results/agent22-429-signed-drift/Branch13_15.lean:

* M * H (n+1) = H n + shift E m for an E-pair;
* M * H (n+1) = H n + shift S m for an S-pair;
* M = 2^(m+2).

The endpoint parity table gives a constant pair kind for m % 4 = 2, and
alternating pair kinds for m % 4 = 0. The theorem below shows that no
infinite safe signed macro-path can have an eventually constant even F-run
length. It does not exclude genuinely variable or periodic run-length
sequences, and it does not itself prove that every original BB(6) path enters
this macro model.

The generic affine_run_bound strengthens the divisibility argument: whenever
the initial affine defect is nonzero, a run of n affine macro steps forces
|M|^n to be at most the absolute value of that defect.
-/

namespace BB429ConstantRun

inductive PairKind where
  | E
  | S
  deriving DecidableEq, Repr

open PairKind

def flip : PairKind → PairKind
  | E => S
  | S => E

def mult (m : Nat) : Int := (2 : Int) ^ (m + 2)

def shift (k : PairKind) (m : Nat) : Int :=
  match k with
  | E => (3 * (m : Int) + 2) * mult m + 8
  | S => (3 * (m : Int) - 6) * mult m + 20

theorem int_pow_dvd_le {M z : Int} (n : Nat)
    (hdiv : M ^ n ∣ z) (hz : z ≠ 0) : M.natAbs ^ n ≤ z.natAbs := by
  obtain ⟨q, hq⟩ := hdiv
  have hqne : q ≠ 0 := by
    intro hq0
    subst q
    simp at hq
    exact hz hq
  have habs : z.natAbs = M.natAbs ^ n * q.natAbs := by
    rw [hq, Int.natAbs_mul, Int.natAbs_pow]
  have hqpos : 0 < q.natAbs := Int.natAbs_pos.mpr hqne
  rw [habs]
  exact Nat.le_mul_of_pos_right (M.natAbs ^ n) hqpos

theorem int_dvd_pow_all_zero {M z : Int} (hM : 2 ≤ M)
    (hdiv : ∀ n : Nat, M ^ n ∣ z) : z = 0 := by
  by_cases hz : z = 0
  · exact hz
  · let N := z.natAbs
    have hN : 0 < N := by
      dsimp [N]
      exact Int.natAbs_pos.mpr hz
    have hMpos : 0 ≤ M := by omega
    have hEq : M = (M.natAbs : Int) := by
      rcases Int.natAbs_eq M with h | h
      · exact h
      · omega
    have hMabs : 2 ≤ M.natAbs := by omega
    have hpowLower : ∀ n : Nat, n + 1 ≤ M.natAbs ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          calc
            n + 1 + 1 ≤ 2 * (n + 1) := by omega
            _ ≤ 2 * M.natAbs ^ n := Nat.mul_le_mul_left 2 ih
            _ ≤ M.natAbs * M.natAbs ^ n :=
              Nat.mul_le_mul_right (M.natAbs ^ n) hMabs
            _ = M.natAbs ^ (n + 1) := by
              rw [Nat.pow_succ]
              ac_rfl
    obtain ⟨q, hq⟩ := hdiv N
    have hmul : z = M ^ N * q := hq
    have habs : z.natAbs = M.natAbs ^ N * q.natAbs := by
      rw [hmul, Int.natAbs_mul, Int.natAbs_pow]
    have hqpos : 0 < q.natAbs := Int.natAbs_pos.mpr (by
      intro hqz
      subst q
      simp at hmul
      exact hz hmul)
    have hpowle : M.natAbs ^ N ≤ N := by
      change M.natAbs ^ N ≤ z.natAbs
      rw [habs]
      exact Nat.le_mul_of_pos_right (M.natAbs ^ N) hqpos
    have h := hpowLower N
    omega

theorem mult_ge_two (m : Nat) : 2 ≤ mult m := by
  have hNat : 2 ≤ 2 ^ (m + 2) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m + 2)
    simpa using h
  have hCast : (2 : Int) ≤ (2 ^ (m + 2) : Nat) := Int.ofNat_le.mpr hNat
  simpa [mult] using hCast

theorem defect_step {M A : Int} (H : Nat → Int)
    (hstep : ∀ n, M * H (n + 1) = H n + A) :
    ∀ n, M * ((M - 1) * H (n + 1) - A) = (M - 1) * H n - A := by
  intro n
  calc
    M * ((M - 1) * H (n + 1) - A) =
        (M - 1) * (M * H (n + 1)) - M * A := by
          rw [Int.mul_sub]
          ac_rfl
    _ = (M - 1) * (H n + A) - M * A := by rw [hstep n]
    _ = (M - 1) * H n - A := by
      calc
        (M - 1) * (H n + A) - M * A =
            (M - 1) * H n + ((M - 1) * A - M * A) := by
              rw [Int.mul_add]
              omega
        _ = (M - 1) * H n + ((M - 1 - M) * A) := by
              rw [← Int.sub_mul]
        _ = (M - 1) * H n - A := by
              have h : M - 1 - M = -1 := by omega
              rw [h]
              omega

theorem iterated_contract {M : Int} (Z : Nat → Int)
    (hstep : ∀ n, M * Z (n + 1) = Z n) :
    ∀ n, M ^ n * Z n = Z 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := hstep n
      calc
        M ^ (n + 1) * Z (n + 1) = M ^ n * (M * Z (n + 1)) := by
          rw [Int.pow_succ]
          ac_rfl
        _ = M ^ n * Z n := by rw [hs]
        _ = Z 0 := ih

theorem algebraE (x y M : Int) (hxy : x - y = 8) :
    x * M + 8 + M * (y * M + 20) =
      (M * M - 1) * y + x + (x + 20) * M := by
  have hterm : M * (y * M) = y * (M * M) := by
    calc
      M * (y * M) = (M * y) * M := by rw [← Int.mul_assoc]
      _ = (y * M) * M := by rw [Int.mul_comm M y]
      _ = y * (M * M) := by rw [Int.mul_assoc]
  rw [Int.mul_add]
  rw [hterm, Int.mul_comm M 20]
  rw [Int.sub_mul]
  simp
  rw [Int.mul_comm y (M * M)]
  rw [Int.add_mul x 20 M]
  have hconst : -y + x = 8 := by
    calc
      -y + x = x + -y := by rw [Int.add_comm]
      _ = 8 := by simpa [Int.sub_eq_add_neg] using hxy
  omega

theorem algebraS (x y M : Int) (hxy : y + 8 = x) :
    y * M + 20 + M * (x * M + 8) =
      (M * M - 1) * x + (x + 20) + x * M := by
  have hterm : M * (x * M) = x * (M * M) := by
    calc
      M * (x * M) = (M * x) * M := by rw [← Int.mul_assoc]
      _ = (x * M) * M := by rw [Int.mul_comm M x]
      _ = x * (M * M) := by rw [Int.mul_assoc]
  rw [Int.mul_add]
  rw [hterm, Int.mul_comm M 8]
  rw [Int.sub_mul]
  simp
  calc
    y * M + 20 + (x * (M * M) + 8 * M) =
        x * (M * M) + (y * M + 8 * M) + 20 := by omega
    _ = x * (M * M) + (y + 8) * M + 20 := by rw [← Int.add_mul]
    _ = x * (M * M) + x * M + 20 := by rw [hxy]
    _ = M * M * x + 20 + x * M := by
          rw [Int.mul_comm x (M * M)]
          omega
    _ = M * M * x - x + (x + 20) + x * M := by
          have hcancel : -x + (x + (20 + x * M)) = 20 + x * M := by
            calc
              -x + (x + (20 + x * M)) = (-x + x) + (20 + x * M) := by rw [← Int.add_assoc]
              _ = (x + -x) + (20 + x * M) := by rw [Int.add_comm (-x) x]
              _ = x + (-x + (20 + x * M)) := by rw [Int.add_assoc]
              _ = 20 + x * M := Int.add_neg_cancel_left x (20 + x * M)
          have htail : (-x + (x + 20)) + x * M = 20 + x * M := by
            calc
              (-x + (x + 20)) + x * M = -x + ((x + 20) + x * M) := by rw [Int.add_assoc]
              _ = -x + (x + (20 + x * M)) := by rw [Int.add_assoc]
              _ = 20 + x * M := hcancel
          have hmain : M * M * x + 20 + x * M =
              M * M * x - x + (x + 20) + x * M := by
            calc
              M * M * x + 20 + x * M = M * M * x + (20 + x * M) := by rw [Int.add_assoc]
              _ = M * M * x + ((-x + (x + 20)) + x * M) := by rw [← htail]
              _ = M * M * x + (-x + (x + 20)) + x * M := by rw [← Int.add_assoc]
              _ = M * M * x - x + (x + 20) + x * M := by
                    rw [Int.sub_eq_add_neg]
                    rw [← Int.add_assoc]
          exact hmain

theorem mult_ge_four (m : Nat) : 4 ≤ mult m := by
  have hNat : 4 ≤ 2 ^ (m + 2) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m + 2)
    simpa using h
  have hCast : (4 : Int) ≤ (2 ^ (m + 2) : Nat) := Int.ofNat_le.mpr hNat
  simpa [mult] using hCast

theorem linear_bound_one (m : Nat) (hm : 5 ≤ m) :
    2 * (3 * m + 22) ≤ 2 ^ (m + 2) := by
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

theorem mixed_remainder_lt {M a b : Int} (hM : 4 ≤ M)
    (h2a : 2 * a ≤ M) (h2b : 2 * b ≤ M) :
    a + b * M < M * M - 1 := by
  have hM0 : 0 ≤ M := by omega
  have hBmult : (2 * b) * M ≤ M * M := Int.mul_le_mul_of_nonneg_right h2b hM0
  have h2rem : 2 * (a + b * M) ≤ M + M * M := by
    calc
      2 * (a + b * M) = 2 * a + 2 * (b * M) := by rw [Int.mul_add]
      _ = 2 * a + (2 * b) * M := by rw [← Int.mul_assoc]
      _ ≤ M + M * M := by omega
  have hMM : 4 * M ≤ M * M := Int.mul_le_mul_of_nonneg_right hM hM0
  have hgap : M + M * M < 2 * (M * M - 1) := by omega
  omega

theorem remainderES_lt (m : Nat) (hm : 4 ≤ m) :
    (3 * (m : Int) + 2) + (3 * (m : Int) + 22) * mult m < mult m * mult m - 1 := by
  by_cases hm4 : m = 4
  · subst m
    simp [mult]
  · have hm5 : 5 ≤ m := by omega
    have hlinNat := linear_bound_one m hm5
    have hlin : 2 * (3 * (m : Int) + 22) ≤ mult m := by
      have hc := Int.ofNat_le.mpr hlinNat
      simpa [mult] using hc
    have hM := mult_ge_four m
    have h2a : 2 * (3 * (m : Int) + 2) ≤ mult m := by omega
    exact mixed_remainder_lt hM h2a hlin

theorem remainderSE_lt (m : Nat) (hm : 4 ≤ m) :
    (3 * (m : Int) + 22) + (3 * (m : Int) + 2) * mult m < mult m * mult m - 1 := by
  by_cases hm4 : m = 4
  · subst m
    simp [mult]
  · have hm5 : 5 ≤ m := by omega
    have hlinNat := linear_bound_one m hm5
    have hlin : 2 * (3 * (m : Int) + 22) ≤ mult m := by
      have hc := Int.ofNat_le.mpr hlinNat
      simpa [mult] using hc
    have hM := mult_ge_four m
    have h2a : 2 * (3 * (m : Int) + 22) ≤ mult m := hlin
    have h2b : 2 * (3 * (m : Int) + 2) ≤ mult m := by omega
    exact mixed_remainder_lt hM h2a h2b

theorem affine_run_bound {M A : Int} (H : Nat → Int) (hstep : ∀ n, M * H (n + 1) = H n + A)
    (hz : (M - 1) * H 0 - A ≠ 0) (n : Nat) :
    M.natAbs ^ n ≤ ((M - 1) * H 0 - A).natAbs := by
  let Z : Nat → Int := fun j => (M - 1) * H j - A
  have hZ : ∀ j, M * Z (j + 1) = Z j := by
    intro j
    dsimp [Z]
    exact defect_step H hstep j
  have hiter := iterated_contract Z hZ
  have hdiv : M ^ n ∣ Z 0 := by
    refine ⟨Z n, ?_⟩
    exact (hiter n).symm
  exact int_pow_dvd_le n hdiv hz

end BB429ConstantRun
