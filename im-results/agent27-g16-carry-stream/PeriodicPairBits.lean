import Std
import Lean

namespace Agent27.G16.PeriodicPair

theorem pow_dvd (a b : Nat) (h : a≤b) : (2^a:Nat) ∣ 2^b := by
  refine ⟨2^(b-a),?_⟩
  rw [← Nat.pow_add]
  congr 1
  omega

/-- A frozen 10 pair in low-to-high order above the small summand
    excludes every power exponent, not just the observed exponent. -/
theorem down_bit_obstruction (a j S R : Nat)
    (hS : S<2^a) (hR : 2^a≤R) (hR' : R<2^(a+1)) :
    (R+2^j)%2^(a+2) ≠ S := by
  by_cases hj : j≤a+1
  · have hp := Nat.pow_le_pow_right (show 0<2 by decide) hj
    have hm : R+2^j<2^(a+2) := by
      rw [show a+2=(a+1)+1 by omega,Nat.pow_succ]
      omega
    rw [Nat.mod_eq_of_lt hm]
    intro he
    have hp0 : 0<2^j := Nat.pow_pos (by decide)
    omega
  · have hd := pow_dvd (a+2) j (by omega)
    have hz := Nat.mod_eq_zero_of_dvd hd
    have hb : R<2^(a+2) := by
      rw [show a+2=(a+1)+1 by omega,Nat.pow_succ]
      omega
    rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hb]
    omega

/-- Once the small sum is below D, a power residue in the folded
    Mersenne expression requires exactly one addition of the modulus. -/
theorem folded_gate (D S L j : Nat) (t : Int)
    (hD : S+1<D) (hS : 2≤S) (hL : L<D) (hj : 2^j≤D)
    (hm : (S:Int)+1-2*(L:Int)-(D:Int)=(2:Int)^j+t*(2*(D:Int)-1)) :
    2*L+2^j=D+S := by
  have hM : 0≤2*(D:Int)-1 := by omega
  have ht : t<0 := by
    by_cases hh : t<0
    · exact hh
    have hp : 0≤t*(2*(D:Int)-1) := Int.mul_nonneg (by omega) hM
    have hpow : 0<(2:Int)^j := Int.pow_pos (by decide)
    omega
  have ht' : -1≤t := by
    by_cases hh : -1≤t
    · exact hh
    have hp := Int.mul_le_mul_of_nonneg_right (show t≤-2 by omega) hM
    have hpow : (2:Int)^j≤(D:Int) := by exact_mod_cast hj
    omega
  have he : t=-1 := by omega
  rw [he] at hm
  have hcast : ((2^j:Nat):Int)=(2:Int)^j := by norm_cast
  omega

theorem folded_down_no_gate (a k j S L R : Nat) (t : Int)
    (hk : a+2≤k) (hj : j≤k)
    (hS : S<2^a) (hS' : 2≤S) (hL : L<2^k)
    (hR : 2^a≤R) (hR' : R<2^(a+1))
    (hbits : (2*L)%2^(a+2)=R)
    (hm : (S:Int)+1-2*(L:Int)-(2:Int)^k =
      (2:Int)^j+t*(2*(2:Int)^k-1)) : False := by
  have hp := Nat.pow_le_pow_right (show 0<2 by decide) hk
  have h4 : 2^(a+2)=4*2^a := by
    rw [Nat.pow_add]
    simp
    omega
  have hD : S+1<2^k := by
    rw [h4] at hp
    omega
  have hcast : ((2^k:Nat):Int)=(2:Int)^k := by norm_cast
  have hsum := folded_gate (2^k) S L j t hD hS' hL
    (Nat.pow_le_pow_right (show 0<2 by decide) hj) (by simpa [hcast] using hm)
  let M := 2^(a+2)
  have hz : 2^k%M=0 := Nat.mod_eq_zero_of_dvd (pow_dvd _ _ hk)
  have hSL : S<M := by dsimp [M]; rw [h4]; omega
  have hRL : R<M := by
    dsimp [M]
    rw [show a+2=(a+1)+1 by omega,Nat.pow_succ]
    omega
  have hmod := congrArg (fun x : Nat => x%M) hsum
  rw [Nat.add_mod (2*L) (2^j) M, Nat.add_mod (2^k) S M,
    hz,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hSL] at hmod
  have hbits' : (2*L)%M=R := hbits
  rw [hbits'] at hmod
  apply down_bit_obstruction a j S R hS hR hR'
  change (R+2^j)%M=S
  rw [Nat.add_mod,Nat.mod_eq_of_lt hRL]
  exact hmod

/-- A zero weighted bit above the mass bound rules out an integral
    periodic weighted average. No construction of the full huge
    quotient is necessary in the concrete witness. -/
theorem zero_bit_nonintegral (N a B W : Nat)
    (ha : a<N) (hB : B<2^a) (hW : 0<W)
    (hbound : W≤(2^N-1)*B)
    (hzero : W%2^(a+1)<2^a) :
    ¬ (2^N-1) ∣ W := by
  intro hd
  obtain ⟨z,hz⟩ := hd
  have hp := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤N by omega)
  have hH : 0<2^N-1 := by omega
  have hzpos : 0<z := by
    by_cases h : z=0
    · rw [h,Nat.mul_zero] at hz
      omega
    · omega
  have hzB : z≤B := by
    rw [hz] at hbound
    exact Nat.le_of_mul_le_mul_left hbound hH
  have hsum : W+z=2^N*z := by
    rw [hz]
    calc
      (2^N-1)*z+z = ((2^N-1)+1)*z := by simp [Nat.add_mul]
      _ = 2^N*z := by rw [Nat.sub_add_cancel (by omega : 1≤2^N)]
  let M := 2^(a+1)
  have hD : 2^N%M=0 := Nat.mod_eq_zero_of_dvd (pow_dvd _ _ (by omega))
  have hzM : z<M := by
    dsimp [M]
    rw [Nat.pow_succ]
    omega
  have hh := congrArg (fun x:Nat => x%M) hsum
  rw [Nat.add_mod W z M,Nat.mul_mod (2^N) z M,hD,Nat.zero_mul,Nat.zero_mod,
    Nat.mod_eq_of_lt hzM] at hh
  have hlt : W%M+z<M := by
    change W%2^(a+1)+z<2^(a+1)
    rw [Nat.pow_succ] at hzero ⊢
    omega
  rw [Nat.mod_eq_of_lt hlt] at hh
  omega

end Agent27.G16.PeriodicPair

#print axioms Agent27.G16.PeriodicPair.down_bit_obstruction
#print axioms Agent27.G16.PeriodicPair.folded_gate
#print axioms Agent27.G16.PeriodicPair.folded_down_no_gate
#print axioms Agent27.G16.PeriodicPair.zero_bit_nonintegral
