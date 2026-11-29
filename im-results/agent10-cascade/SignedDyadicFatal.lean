import Lean

namespace BB6.Agent10.SignedDyadic

/-- Signed small residues, including zero, cannot produce the direct fatal
    equality when the high coefficient is a multiple of three. -/
theorem no_direct (q C b v U : Int)
    (hC : 3 ∣ C) (hU : ¬ 3 ∣ U) (hqU : q ∣ U)
    (hsmall : (b + v).natAbs < q.natAbs) :
    q * C + b ≠ U - v := by
  intro heq
  have hdiv := Int.dvd_sub hqU (Int.dvd_mul_right q C)
  have hdiv' : q ∣ b + v := by
    have h : U - q * C = b + v := by omega
    rwa [h] at hdiv
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv' hsmall
  have he : U = q * C := by omega
  exact hU (he ▸ Int.dvd_trans hC (Int.dvd_mul_left q C))

/-- If q and d are comparable powers of two, a signed small residual term
    cannot give a fatal even exit. The case of exact signed cancellation
    is rejected by the multiple-of-three high coefficient. -/
theorem no_even (q C b v U d : Int)
    (hC : 3 ∣ C) (hb : 3 ∣ b) (hU : ¬ 3 ∣ U) (hqU : q ∣ U)
    (hcomp : q ∣ d ∨ d ∣ q) (hd : 1 ≤ d)
    (hsmall : (b.natAbs + v.natAbs) * (v.natAbs + 1) < q.natAbs) :
    q * C + b + d * v ≠ U + v := by
  intro heq
  have hT : U - q * C = b + (d - 1) * v := by grind
  have hqT : q ∣ b + (d - 1) * v := by
    rw [← hT]
    exact Int.dvd_sub hqU (Int.dvd_mul_right q C)
  by_cases he : b = v
  · have hv : 3 ∣ v := he ▸ hb
    have hUeq : U = q * C + d * v := by omega
    have hdv : 3 ∣ d * v := Int.dvd_trans hv (Int.dvd_mul_left d v)
    have hqC : 3 ∣ q * C := Int.dvd_trans hC (Int.dvd_mul_left q C)
    exact hU (hUeq ▸ Int.dvd_add hqC hdv)
  have hbv : (b - v).natAbs ≤ b.natAbs + v.natAbs := Int.natAbs_sub_le b v
  have hsmall' : b.natAbs + v.natAbs < q.natAbs := by
    have h := Nat.le_mul_of_pos_right (n := b.natAbs + v.natAbs) (m := v.natAbs + 1) (by omega)
    omega
  have hbd : b + (d - 1) * v - d * v = b - v := by grind
  have hdn : d.natAbs ≤ b.natAbs + v.natAbs := by
    rcases hcomp with hqd | hdq
    · have hqv := Int.dvd_trans hqd (Int.dvd_mul_right d v)
      have hh := Int.dvd_sub hqT hqv
      rw [hbd] at hh
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega)
      exact False.elim (he (by omega))
    · have hdT := Int.dvd_trans hdq hqT
      have hh := Int.dvd_sub hdT (Int.dvd_mul_right d v)
      rw [hbd] at hh
      have hpos : 0 < (b - v).natAbs := Int.natAbs_pos.mpr (by omega)
      have hle := Nat.le_of_dvd hpos (Int.natAbs_dvd_natAbs.mpr hh)
      omega
  have hd1 : (d - 1).natAbs ≤ d.natAbs := by omega
  have hmul : (d - 1).natAbs * v.natAbs ≤ (b.natAbs + v.natAbs) * v.natAbs :=
    Nat.mul_le_mul_right _ (Nat.le_trans hd1 hdn)
  have hbound : (b + (d - 1) * v).natAbs ≤ (b.natAbs + v.natAbs) * (v.natAbs + 1) := by
    have h := Int.natAbs_add_le b ((d - 1) * v)
    rw [Int.natAbs_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hqT (by omega)
  have hUeq : U = q * C := by omega
  exact hU (hUeq ▸ Int.dvd_trans hC (Int.dvd_mul_left q C))

/-- Comparability of integral powers of two. -/
theorem two_pow_dvd_of_le {a h : Nat} (hle : h ≤ a) : (2 : Int)^h ∣ 2^a := by
  rw [← Nat.add_sub_of_le hle, Int.pow_add]
  exact Int.dvd_mul_right _ _

/-- A nonzero signed residue smaller than 2^a pins the exact power-of-two
    divisibility of the whole expression to below a. -/
theorem small_remainder {a h : Nat} {C T : Int}
    (hT : T ≠ 0) (hsmall : T.natAbs < 2^a)
    (hdiv : (2 : Int)^h ∣ 2^a * C + T) :
    h < a ∧ (2 : Int)^h ∣ T := by
  by_cases hle : a ≤ h
  · have h1 := Int.dvd_trans (two_pow_dvd_of_le hle) hdiv
    have h2 := Int.dvd_sub h1 (Int.dvd_mul_right ((2 : Int)^a) C)
    have h3 : (2 : Int)^a ∣ T := by
      have he : (2 : Int)^a * C + T - 2^a * C = T := by omega
      rwa [he] at h2
    have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by simpa [Int.natAbs_pow] using hsmall)
    exact False.elim (hT h4)
  · have ha : h < a := by omega
    refine ⟨ha, ?_⟩
    have h1 := Int.dvd_mul_of_dvd_left (two_pow_dvd_of_le (Nat.le_of_lt ha)) (c := C)
    have h2 := Int.dvd_sub hdiv h1
    have he : (2 : Int)^a * C + T - 2^a * C = T := by omega
    rwa [he] at h2

/-- The exact two-odd history identity, without a sign assumption. -/
theorem odd_exit_identity (q M C b v w f d D : Int)
    (hD : w * D = q * M + v - (q * C + b))
    (hP : 2 * f * d + D = q * M + v) :
    2 * w * f * d = q * ((w - 1) * M + C) + ((w - 1) * v + b) := by
  grind

/-- Exact signed affine representation after a nonresonant odd exit. -/
theorem ordinary_child (q q' M C b v w f d D c B : Int)
    (hD : w * D = q * M + v - (q * C + b))
    (hP : 2 * f * d + D = q * M + v)
    (hq : q = (2 * w * f) * q')
    (hc : (w - 1) * v + b = (2 * w * f) * c)
    (hnz : 2 * w * f ≠ 0) :
    B * d = q' * (B * ((w - 1) * M + C)) + B * c := by
  have h := odd_exit_identity q M C b v w f d D hD hP
  rw [hq, hc] at h
  have heq : (2 * w * f) * d = (2 * w * f) * (q' * ((w - 1) * M + C) + c) := by grind
  have hd := Int.eq_of_mul_eq_mul_left hnz heq
  rw [hd]
  grind

/-- Primary resonance b=v removes the deficit's large dyadic factor;
    the next source parameter is recomposed around 8*2^K. -/
theorem resonant_child (q M C v d c R f B q' : Int)
    (hR : R = M - C) (hc : 2 * c = v - R)
    (hP : 2 * f * d + R = q * M + v)
    (hq : q * M = 2 * f * q') (hf : f ≠ 0)
    (hdiv : f ∣ c) : ∃ c', c = f * c' ∧ B * d = q' * B + B * c' := by
  obtain ⟨c', hc'⟩ := hdiv
  refine ⟨c', hc', ?_⟩
  have h : (2 * f) * d = (2 * f) * (q' + c') := by grind
  have hnz : 2 * f ≠ 0 := by omega
  have hd := Int.eq_of_mul_eq_mul_left hnz h
  rw [hd]
  grind

#print axioms two_pow_dvd_of_le
#print axioms small_remainder
#print axioms odd_exit_identity
#print axioms ordinary_child
#print axioms resonant_child
#print axioms no_direct
#print axioms no_even
end BB6.Agent10.SignedDyadic
