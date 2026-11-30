import Lean

namespace BB6.Agent10.DepthFreePrecision

private theorem pow_div {a n : Nat} (h : a ≤ n) : (2:Int)^a ∣ (2:Int)^n := by
  have h' : n = a + (n-a) := by omega
  rw [h', Int.pow_add]
  exact Int.dvd_mul_right _ _

/-- Signed precision implies primary resonance for every successful
even level exit, and bounds its closing depth. -/
theorem signed_even_return (a n C M v q : Nat) (b : Int)
    (hC : C%2=1) (hM : M%2=0)
    (hq : v < q) (hq2 : q ≤ 2*v)
    (hs : (b.natAbs+v)*(2*v+1)<2^a)
    (heq : (2:Int)^a*(C:Int)+b+(2:Int)^n*(q:Int)
       = (2:Int)^a*(M:Int)+(v:Int)) :
    b=(v:Int) ∧ 2^a ≤ 2^n*q := by
  let B := b.natAbs+v
  have hB : B < 2^a := by
    have hh : B ≤ B*(2*v+1) := by
      calc
        B = B*1 := by simp
        _ ≤ B*(2*v+1) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.lt_of_le_of_lt hh hs
  have hd : (2:Int)^a ∣ b+(2:Int)^n*(q:Int)-(v:Int) := by
    refine ⟨(M:Int)-(C:Int), ?_⟩
    rw [Int.mul_sub]
    omega
  have hbv : b=(v:Int) := by
    by_cases hn : b=(v:Int)
    · exact hn
    · exfalso
      have hne : b-(v:Int) ≠ 0 := by omega
      have habs : (b-(v:Int)).natAbs ≤ B := by
        simpa [B] using Int.natAbs_sub_le b (v:Int)
      have hnlt : n<a := by
        by_cases hh : n<a
        · exact hh
        · exfalso
          have hd2 : (2:Int)^a ∣ (2:Int)^n*(q:Int) :=
            Int.dvd_mul_of_dvd_left (pow_div (by omega))
          have h3 := Int.dvd_sub hd hd2
          have he : b+(2:Int)^n*(q:Int)-(v:Int)-(2:Int)^n*(q:Int)
            = b-(v:Int) := by omega
          rw [he] at h3
          exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3
            (by simpa [Int.natAbs_pow] using Nat.lt_of_le_of_lt habs hB))
      have hd2 : (2:Int)^n ∣ b+(2:Int)^n*(q:Int)-(v:Int) :=
        Int.dvd_trans (pow_div (by omega)) hd
      have hd3 := Int.dvd_sub hd2 (Int.dvd_mul_right ((2:Int)^n) (q:Int))
      have he : b+(2:Int)^n*(q:Int)-(v:Int)-(2:Int)^n*(q:Int)
          = b-(v:Int) := by omega
      rw [he] at hd3
      have hnle : 2^n ≤ B := by
        have hn0 : 0 < (b-(v:Int)).natAbs := Int.natAbs_pos.mpr hne
        have hh := Nat.le_of_dvd hn0 (Int.natAbs_dvd_natAbs.mpr hd3)
        exact Nat.le_trans (by simpa [Int.natAbs_pow] using hh) habs
      have hT : (b+(2:Int)^n*(q:Int)-(v:Int)).natAbs ≤ B*(2*v+1) := by
        have hh : (b-(v:Int)+(2:Int)^n*(q:Int)).natAbs
            ≤ (b-(v:Int)).natAbs+((2:Int)^n*(q:Int)).natAbs :=
          Int.natAbs_add_le _ _
        rw [Int.natAbs_mul, Int.natAbs_pow] at hh
        simp at hh
        have hprod := Nat.mul_le_mul hnle hq2
        have he2 : b+(2:Int)^n*(q:Int)-(v:Int)
          = b-(v:Int)+(2:Int)^n*(q:Int) := by omega
        rw [he2, Nat.mul_add, Nat.mul_one]
        omega
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
        (by simpa [Int.natAbs_pow] using Nat.lt_of_le_of_lt hT hs)
      have hCM : (2:Int)^a*(C:Int) = (2:Int)^a*(M:Int) := by omega
      have hpos : (2:Int)^a ≠ 0 := by exact Int.pow_ne_zero (by decide)
      have hEq := Int.eq_of_mul_eq_mul_left hpos hCM
      omega
  refine ⟨hbv, ?_⟩
  rw [hbv] at hd
  have hd' : (2:Int)^a ∣ (2:Int)^n*(q:Int) := by
    have he : (v:Int)+(2:Int)^n*(q:Int)-(v:Int) = (2:Int)^n*(q:Int) := by omega
    rwa [he] at hd
  have hqpos : 0 < q := by omega
  have hp : 0<2^n*q := Nat.mul_pos (Nat.pow_pos (by decide)) hqpos
  have hle := Nat.le_of_dvd hp (by
    have hh := Int.natAbs_dvd_natAbs.mpr hd'
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hh)
  exact hle

/-- At resonance B=2v. The closing depth must pay the remaining
precision ratio itself; no charge for preceding same-level depths. -/
theorem closing_depth_budget (A0 A B0 F v n : Nat)
    (hv : 0 < v)
    (hprop : A0*(2*v) ≤ A*(B0*F))
    (hA : A ≤ 2^n*(2*v)) :
    A0 ≤ 2^n*(B0*F) := by
  apply Nat.le_of_mul_le_mul_right (c := 2*v) _ (by omega)
  calc
    A0*(2*v) ≤ A*(B0*F) := hprop
    _ ≤ (2^n*(2*v))*(B0*F) := Nat.mul_le_mul_right _ hA
    _ = (2^n*(B0*F))*(2*v) := by ac_rfl

#print axioms signed_even_return
#print axioms closing_depth_budget
end BB6.Agent10.DepthFreePrecision
