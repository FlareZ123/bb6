import Std

namespace Agent7EvenParentFatal

/-- If a dyadic congruence between two small positive residues has a very
large modulus, the residues must agree, even when the inserted power w
is arbitrary. No cutoff on w. -/
theorem dyadic_small_residue_eq (a w b v C Y : Nat)
    (hb : 0 < b) (hv : 0 < v)
    (hsize : (b+v)*(v+1) < 2^a)
    (heq : 2^a*C+b+2^w*v = 2^a*Y+v) : b = v := by
  have hsmall : b+v < 2^a := by
    have hmul := Nat.mul_le_mul_left (b+v) (show 1 ≤ v+1 by omega)
    simp only [Nat.mul_one] at hmul
    omega
  have hmod (M : Nat) (hM : M ∣ 2^a) :
      (b+2^w*v)%M = v%M := by
    obtain ⟨k,hk⟩ := hM
    have he : M*(k*C)+(b+2^w*v) = M*(k*Y)+v := by
      rw [hk] at heq
      simpa only [Nat.mul_assoc, Nat.add_assoc] using heq
    simpa only [Nat.mul_add_mod_self_left] using
      congrArg (fun z : Nat => z%M) he
  have hlarge (M : Nat) (hM : M ∣ 2^a) (hW : M ∣ 2^w)
      (hMb : b < M) (hMv : v < M) : b = v := by
    obtain ⟨k,hk⟩ := hW
    have he := hmod M hM
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hMb, Nat.mod_eq_of_lt hMv] at he
    exact he
  by_cases hwa : a ≤ w
  · exact hlarge (2^a) (dvd_refl _) (Nat.pow_dvd_pow 2 hwa)
      (by omega) (by omega)
  · by_cases hsame : b = v
    · exact hsame
    · have h2 : 2^w ≤ b+v := by
        by_cases hle : 2^w ≤ b+v
        · exact hle
        · exact False.elim (hsame (hlarge (2^w)
            (Nat.pow_dvd_pow 2 (by omega : w≤a)) (dvd_refl _)
            (by omega) (by omega)))
      have hmul := Nat.mul_le_mul_right v h2
      have hprod : (b+v)*(v+1) = (b+v)*v+(b+v) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hsum : b+2^w*v < 2^a := by omega
      have he := hmod (2^a) (dvd_refl _)
      rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (by omega : v < 2^a)] at he
      have hp : 0 < 2^w := Nat.pow_pos (by decide)
      have hvle := Nat.mul_le_mul_right v (show 1 ≤ 2^w by omega)
      simp only [Nat.one_mul] at hvle
      omega

theorem pow2_not_divisible_three (n : Nat) : (2^n)%3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hlt : 2^n%3 < 3 := Nat.mod_lt _ (by decide)
    have hcases : 2^n%3=1 ∨ 2^n%3=2 := by omega
    rcases hcases with h | h <;>
      rw [Nat.pow_succ, Nat.mul_mod, h] <;> decide

/-- Direct odd-output fatality is incompatible with a nonzero small
additive part in the child coordinate. -/
theorem no_direct (a n b C x : Nat)
    (hb : 0 < b) (hsize : b+2*n+3 < 2^a)
    (han : a ≤ n+3)
    (hx : x=2^a*C+b)
    (hf : x+2*n+3=2^(n+3)) : False := by
  obtain ⟨Y,hY⟩ := Nat.pow_dvd_pow 2 han
  have he : 2^a*C+(b+2*n+3)=2^a*Y := by
    rw [hx,hY] at hf
    omega
  have hm := congrArg (fun z : Nat => z%(2^a)) he
  simp only [Nat.mul_add_mod_self_left, Nat.mul_mod_right,
    Nat.mod_eq_of_lt hsize] at hm
  omega

/-- An odd child with a small positive additive part divisible by 3
cannot enter a fatal height via any number of same-level even resets
and one final even exit. The source child itself is divisible by 3. -/
theorem no_even_tail (a w b C x L : Nat)
    (hb : 0 < b) (hb3 : 3 ∣ b) (hx3 : 3 ∣ x)
    (hsize : (b+(2*L+5))*(2*L+6) < 2^a)
    (haL : a ≤ L+4)
    (hx : x=2^a*C+b)
    (hf : x+2^w*(2*L+5)=2^(L+4)+(2*L+5)) : False := by
  obtain ⟨Y,hY⟩ := Nat.pow_dvd_pow 2 haL
  have he : 2^a*C+b+2^w*(2*L+5)=2^a*Y+(2*L+5) := by
    rw [hx,hY] at hf
    exact hf
  have hs : (b+(2*L+5))*((2*L+5)+1) < 2^a := by
    simpa only [show (2*L+5)+1=2*L+6 by omega] using hsize
  have hv := dyadic_small_residue_eq a w b (2*L+5) C Y hb (by omega) hs he
  have hv3 : 3 ∣ 2*L+5 := hv ▸ hb3
  obtain ⟨d,hd⟩ := hv3
  obtain ⟨e,he⟩ := hx3
  have hm := congrArg (fun z : Nat => z%3) hf
  rw [he,hd] at hm
  have hterm : 2^w*(3*d)=3*(2^w*d) := by ac_rfl
  rw [hterm] at hm
  simp only [Nat.mul_add_mod_self_left, Nat.mul_mod_right,
    Nat.add_mul_mod_self_left] at hm
  exact pow2_not_divisible_three (L+4) hm.symm

#print axioms dyadic_small_residue_eq
#print axioms no_direct
#print axioms no_even_tail
end Agent7EvenParentFatal
