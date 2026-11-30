import Mathlib
namespace BB6.Agent46Dyadic

/-- The integer quotient of a sparse dyadic sum, when it exists, lies in a
    short interval around the sum of truncated per-term quotients.
    B is the common radix; t is the number of terms. The two hypotheses
    are exactly the strict per-term bounds summed by triangle inequality. -/
theorem correction_bound (B S Q t k : Int) (hB : 0 < B) (ht : 0 < t)
    (hS : 2*|S| ≤ t*B*B) (hQ : |S-Q*B| < t*B)
    (he : S=k*(B+3)) : |k-Q| < 3*t := by
  have hB3 : 0 ≤ B+3 := by omega
  have hK : 2*|k| *B ≤ t*B*B := by
    rw [he,abs_mul,abs_of_nonneg hB3] at hS
    nlinarith [abs_nonneg k]
  have hK2 : 2*|k| ≤ t*B := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) hB
    nlinarith
  have hEq : (k-Q)*B = (S-Q*B)-3*k := by rw [he]; ring
  have hAbs : |(k-Q)*B| ≤ |S-Q*B| +3*|k| := by
    rw [hEq]
    calc
      |S-Q*B-3*k| ≤ |S-Q*B-0| +|0-3*k| := abs_sub_le _ _ _
      _ = |S-Q*B| +3*|k| := by simp [abs_mul]
  rw [abs_mul,abs_of_pos hB] at hAbs
  by_contra! h
  have hh := mul_le_mul_of_nonneg_right h hB.le
  nlinarith [mul_pos ht hB]

/-- Modulo any word base M dividing B, the correction is determined by
    the low word of the original sparse sum and approximate quotient. -/
theorem correction_mod (B S Q k M inv : Int)
    (hB : B ≡ 0 [ZMOD M]) (hI : inv*3 ≡ 1 [ZMOD M])
    (he : S=k*(B+3)) : k-Q ≡ inv*S-Q [ZMOD M] := by
  have hD : B+3 ≡ 3 [ZMOD M] := by
    simpa using hB.add (Int.ModEq.refl (n:=M) 3)
  have hs : S ≡ k*3 [ZMOD M] := by
    rw [he]
    exact (Int.ModEq.refl (n:=M) k).mul hD
  have hi : inv*(k*3) ≡ k [ZMOD M] := by
    rw [show inv*(k*3)=k*(inv*3) by ring]
    simpa only [mul_one] using (Int.ModEq.refl (n:=M) k).mul hI
  exact (((Int.ModEq.refl (n:=M) inv).mul hs).trans hi).symm.sub
    (Int.ModEq.refl (n:=M) Q)

/-- The exact low-word rejection lemma instantiated with the unsigned
    64-bit inverse of three, 0xAAAAAAAAAAAAAAAB. -/
theorem lowword_necessary (m : Nat) (S Q t : Int)
    (hm : 64 ≤ m) (ht : 0 < t)
    (hS : 2*|S| ≤ t*(2:Int)^m*2^m)
    (hQ : |S-Q*2^m| < t*2^m)
    (hDiv : ((2:Int)^m+3) ∣ S) :
    ∃ d : Int, |d| < 3*t ∧
      d ≡ 12297829382473034411*S-Q [ZMOD (2:Int)^64] := by
  obtain ⟨k,hk⟩ := hDiv
  have he : S=k*((2:Int)^m+3) := by rw [hk]; ring
  have hB : 0 < (2:Int)^m := by positivity
  have hd := correction_bound (2^m) S Q t k hB ht hS hQ he
  have hM : (2:Int)^m ≡ 0 [ZMOD (2:Int)^64] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨j,rfl⟩ : ∃ j : Nat, m=64+j := ⟨m-64,by omega⟩
    rw [pow_add]
    exact ⟨-(2:Int)^j,by ring⟩
  have hI : (12297829382473034411:Int)*3 ≡ 1 [ZMOD (2:Int)^64] := by decide
  exact ⟨k-Q,hd,correction_mod (2^m) S Q k (2^64) 12297829382473034411 hM hI he⟩

#print axioms correction_bound
#print axioms correction_mod
#print axioms lowword_necessary
end BB6.Agent46Dyadic
