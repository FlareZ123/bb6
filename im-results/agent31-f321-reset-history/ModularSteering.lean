import TerminalRay

open BB6.Agent2F321PeriodicGrowth
open BB6.Agent2F321TerminalRay

namespace BB6.Agent31F321ModularSteering

/-- A positive power of two is congruent to one modulo every positive odd modulus. -/
theorem coprime_two_of_odd {m : Nat} (hodd : m % 2 = 1) : Nat.Coprime m 2 := by
  unfold Nat.Coprime
  have hmpos : 0 < m := by omega
  have hpos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_left 2 hmpos
  have hle : Nat.gcd m 2 ≤ 2 :=
    Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right m 2)
  have hne : Nat.gcd m 2 ≠ 2 := by
    intro hg
    have hdiv : 2 ∣ m := by
      rw [← hg]
      exact Nat.gcd_dvd_left m 2
    have hzero : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    omega
  omega

theorem dvd_pow_sub_one {m a n : Nat} (h : m ∣ a - 1) : m ∣ a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul : m ∣ a ^ n * (a - 1) := by
        rcases h with ⟨q, hq⟩
        refine ⟨a ^ n * q, ?_⟩
        calc
          a ^ n * (a - 1) = a ^ n * (m * q) := by rw [hq]
          _ = m * (a ^ n * q) := by ac_rfl
      have hsum : a ^ (n + 1) - 1 = a ^ n * (a - 1) + (a ^ n - 1) := by
        rw [Nat.pow_succ, Nat.mul_sub_left_distrib]
        omega
      rw [hsum]
      exact Nat.dvd_add hmul ih

theorem period_from_duplicate {m i j : Nat} (hmpos : 0 < m)
    (hodd : m % 2 = 1) (hij : i < j)
    (hmod : 2 ^ i % m = 2 ^ j % m) :
    ∃ q : Nat, 2 ^ (j - i) = m * q + 1 := by
  let r := 2 ^ i % m
  have hrle : r ≤ 2 ^ i := by
    dsimp [r]
    exact Nat.mod_le _ _
  have hdivi : m ∣ 2 ^ i - r := by
    refine ⟨2 ^ i / m, ?_⟩
    have hrep : 2 ^ i / m * m + r = 2 ^ i := by
      simpa [r] using Nat.div_add_mod' (2 ^ i) m
    omega
  have hrj : r = 2 ^ j % m := by
    dsimp [r]
    exact hmod
  have hdivj : m ∣ 2 ^ j - r := by
    refine ⟨2 ^ j / m, ?_⟩
    have hrep : 2 ^ j / m * m + r = 2 ^ j := by
      rw [hrj]
      exact Nat.div_add_mod' (2 ^ j) m
    omega
  have hpowle : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 2 > 0) hij
  have hsuble : 2 ^ i - r ≤ 2 ^ j - r := Nat.sub_le_sub_right hpowle r
  have hdiff : m ∣ 2 ^ j - 2 ^ i := by
    have h := Nat.dvd_sub hdivj hdivi
    have heq : (2 ^ j - r) - (2 ^ i - r) = 2 ^ j - 2 ^ i := by omega
    rw [heq] at h
    exact h
  have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
    calc
      2 ^ j = 2 ^ (j - i) * 2 ^ i := (Nat.pow_sub_mul_pow 2 hij).symm
      _ = 2 ^ i * 2 ^ (j - i) := Nat.mul_comm _ _
  have hfactor : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib]
    simp
  have hmul : m ∣ 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [← hfactor]
    exact hdiff
  have hcop : Nat.Coprime m (2 ^ i) := (coprime_two_of_odd hodd).pow_right i
  have hdiv : m ∣ 2 ^ (j - i) - 1 := hcop.dvd_of_dvd_mul_left hmul
  rcases hdiv with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  omega

/-- Finite pigeonhole on the first m+1 powers, followed by cancellation of 2^i. -/
theorem odd_power_period (m : Nat) (hmpos : 0 < m) (hodd : m % 2 = 1) :
    ∃ r : Nat, 0 < r ∧ ∃ q : Nat, 2 ^ r = m * q + 1 := by
  by_contra h
  let xs := (List.range (m + 1)).map (fun i => 2 ^ i % m)
  have hno : ∀ i j : Nat, i < j → 2 ^ i % m ≠ 2 ^ j % m := by
    intro i j hij heq
    obtain ⟨q, hq⟩ := period_from_duplicate hmpos hodd hij heq
    exact h ⟨j - i, by omega, q, hq⟩
  have hnodup : xs.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj heq
    have hi' : i < m + 1 := by simpa [xs] using hi
    have hj' : j < m + 1 := by simpa [xs] using hj
    have hval : 2 ^ i % m = 2 ^ j % m := by simpa [xs] using heq
    by_contra hne
    have hlt : i < j ∨ j < i := by omega
    rcases hlt with hlt | hlt
    · exact (hno i j hlt hval).elim
    · exact (hno j i hlt hval.symm).elim
  have hsub : xs ⊆ List.range m := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    simp only [List.mem_range]
    exact Nat.mod_lt _ hmpos
  have hle : xs.length ≤ (List.range m).length :=
    hnodup.length_le_of_subset hsub
  have hlen : xs.length = m + 1 := by simp [xs]
  simp at hle
  omega

end BB6.Agent31F321ModularSteering

#print axioms BB6.Agent31F321ModularSteering.odd_power_period
