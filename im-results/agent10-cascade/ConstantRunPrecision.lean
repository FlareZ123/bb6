import Std

namespace BB6.Agent10.ConstantRunPrecision

/-- Integer residual after subtracting the rational periodic particular solution. -/
def ResidualPath (P R : Nat) (y : Nat → Int) (n : Nat) : Prop :=
  ∀ i < n, (P : Int) * y (i+1) = (R : Int) * y i

theorem residual_compose (P R : Nat) (y : Nat → Int) (n : Nat)
    (hp : ResidualPath P R y n) :
    (P : Int)^n * y n = (R : Int)^n * y 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpre : ResidualPath P R y n := fun i hi => hp i (by omega)
    have hlast := hp n (by omega)
    calc
      (P : Int)^(n+1) * y (n+1) = (P : Int)^n * ((P : Int) * y (n+1)) := by
        simp [Int.pow_succ, Int.mul_assoc]
      _ = (P : Int)^n * ((R : Int) * y n) := by rw [hlast]
      _ = (R : Int) * ((P : Int)^n * y n) := by
        simp [Int.mul_left_comm]
      _ = (R : Int) * ((R : Int)^n * y 0) := by rw [ih hpre]
      _ = (R : Int)^(n+1) * y 0 := by simp [Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]

/-- An odd multiplier cannot pay the binary precision debt of an integral residual. -/
theorem residual_pow_dvd (H A n : Nat) (y : Nat → Int)
    (hp : ResidualPath (2^H) (3^A) y n) : 2^(H*n) ∣ (y 0).natAbs := by
  have h := residual_compose (2^H) (3^A) y n hp
  have ha := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, ← Int.natCast_pow, Int.natAbs_natCast, ← Nat.pow_mul] at ha
  have hd : 2^(H*n) ∣ 3^(A*n) * (y 0).natAbs := ⟨(y n).natAbs, ha.symm⟩
  have hg : Nat.gcd (2^(H*n)) (3^(A*n)) = 1 :=
    Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 2 3 = 1)
  have h' := (Nat.dvd_gcd_mul_iff_dvd_mul).2 hd
  rw [hg, Nat.one_mul] at h'
  exact h'

/-- Nonzero residual plus initial bit-size bound gives an upper bound on the total
    denominator exponent consumed by all complete periods. -/
theorem residual_precision_bound (H A n K : Nat) (y : Nat → Int)
    (hp : ResidualPath (2^H) (3^A) y n)
    (hnz : y 0 ≠ 0) (hsize : (y 0).natAbs ≤ 2^K) : H*n ≤ K := by
  have hdiv := residual_pow_dvd H A n y hp
  have hpos : 0 < (y 0).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hnz)
  have hb : 2^(H*n) ≤ 2^K := Nat.le_trans (Nat.le_of_dvd hpos hdiv) hsize
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hb

/-- Second differences cancel the affine correction in the periodic particular
    solution. The abstract equation is over integer numerators, so no rational
    arithmetic or real dynamics is assumed by this kernel lemma. -/
theorem second_difference (M C B E G q0 : Int) (x0 x1 x2 : Int)
    (h0 : M*x0 = C*q0 + E)
    (h1 : M*x1 = C*q0*G + B + E)
    (h2 : M*x2 = C*q0*G*G + 2*B + E) :
    M*(x2-2*x1+x0) = C*q0*(G-1)*(G-1) := by
  calc
    M*(x2-2*x1+x0) = M*x2 - 2*(M*x1) + M*x0 := by grind
    _ = C*q0*(G-1)*(G-1) := by rw [h2,h1,h0]; grind

#print axioms residual_compose
#print axioms residual_pow_dvd
#print axioms residual_precision_bound
#print axioms second_difference

end BB6.Agent10.ConstantRunPrecision
