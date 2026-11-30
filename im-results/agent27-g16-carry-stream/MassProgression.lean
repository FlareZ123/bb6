import UniformCascade

namespace Agent27.G16

/-! One finite phase check excludes all repetitions of a periodic
absorbing-top power candidate. These are arithmetic theorems; the
all-depth authentic birth condition remains open. -/

theorem progression_power_excluded (q M a : Nat)
    (hMpos : 0<M) (hM : 2^a ∣ M) (hq : ¬ 2^a ∣ q)
    (h0 : ∀ k : Nat, q≠2^k) (n k : Nat) :
    q+M*n≠2^k := by
  intro he
  by_cases hn : n=0
  · exact h0 k (by simpa [hn] using he)
  by_cases hka : a≤k
  · have hp : (2:Nat)^a ∣ 2^k := by
      refine ⟨2^(k-a),?_⟩
      rw [← Nat.pow_add]
      have ht : a+(k-a)=k := by omega
      rw [ht]
    have hMn : (2:Nat)^a ∣ M*n := by
      obtain ⟨v,hv⟩ := hM
      exact ⟨v*n,by rw [hv,Nat.mul_assoc]⟩
    have hd : (2:Nat)^a ∣ q+M*n := by rw [he]; exact hp
    have hdmod := Nat.mod_eq_zero_of_dvd hd
    have hnmod := Nat.mod_eq_zero_of_dvd hMn
    rw [Nat.add_mod,hnmod,Nat.add_zero,Nat.mod_mod] at hdmod
    exact hq (Nat.dvd_of_mod_eq_zero hdmod)
  · have hb : (2:Nat)^a≤M := Nat.le_of_dvd hMpos hM
    have hp : (2:Nat)^(k+1)≤2^a := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at hp
    have hpos : 0<(2:Nat)^k := Nat.pow_pos (by omega)
    have hl : M≤M*n := by
      have ht := Nat.mul_le_mul_left M (show 1≤n by omega)
      simpa using ht
    omega

theorem two_pow_mod5_ne_zero (k : Nat) : (2:Nat)^k%5≠0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    have h := Nat.mod_lt ((2:Nat)^k) (by decide : 0<5)
    omega

theorem progression_five_excluded (q M n k : Nat)
    (hq : 5∣q) (hM : 5∣M) : q+M*n≠2^k := by
  intro he
  have hqmod := Nat.mod_eq_zero_of_dvd hq
  have hMmod := Nat.mod_eq_zero_of_dvd hM
  have hs : (q+M*n)%5=0 := by
    rw [Nat.add_mod,hqmod,Nat.mul_mod,hMmod]
    simp
  rw [he] at hs
  exact two_pow_mod5_ne_zero k hs

end Agent27.G16

#print axioms Agent27.G16.progression_power_excluded
#print axioms Agent27.G16.progression_five_excluded
