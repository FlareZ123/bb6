import DigitComplexity

namespace Signed429Digit
open Signed429

/-- Every sufficiently long length has more than n^2/4096 distinct binary
factors, witnessed by M even-indexed starting positions. -/
theorem quadratic_all_lengths {u r : Nat → Nat} {d : Nat → Digit}
    (h : InfinitePath u r d) :
    ∃ n0, ∀ n, n0≤n → ∃ M, n*n<4096*M ∧
      ∀ a c, a<c → c<M → ¬ (∀ i, i<n → mark (d (2*a+i))=mark (d (2*c+i))) := by
  let k0 := 8*r 0+6
  refine ⟨2^k0,?_⟩
  intro n hn
  have hnpos : 0<n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  let k := n.log2
  have hk0 : k0≤k := (Nat.le_log2 (by omega : n≠0)).mpr hn
  have hk : 6≤k := by dsimp [k0] at hk0; omega
  have hR : 8*r 0≤4^k := by
    have hpow : k<4^k := Nat.lt_pow_self (by decide)
    dsimp [k0] at hk0
    omega
  have hlow : 2^k≤n := (Nat.le_log2 (by omega : n≠0)).mp (by dsimp [k]; omega)
  have hhigh : n<2^(k+1) := (Nat.log2_lt (by omega : n≠0)).mp (by dsimp [k]; omega)
  let M := 4^(k-5)
  have hM : 4^k=1024*M := by
    dsimp [M]
    calc
      4^k = 4^(k-5+5) := by congr 1; omega
      _ = 1024*4^(k-5) := by rw [Nat.pow_add,Nat.mul_comm]
  have hsquare : (2^(k+1))*(2^(k+1))=4096*M := by
    calc
      (2^(k+1))*(2^(k+1)) = 4^(k+1) := by rw [show (4:Nat)=2*2 by decide,Nat.mul_pow]
      _ = 4096*M := by rw [Nat.pow_succ,hM]; omega
  have hsq1 := Nat.mul_lt_mul_of_pos_right hhigh hnpos
  have hsq2 := Nat.mul_le_mul_left (2^(k+1)) (Nat.le_of_lt hhigh)
  have hsq : n*n<4096*M := by omega
  refine ⟨M,hsq,?_⟩
  intro a c hac hc he
  exact quadratic_dyadic_factor_complexity h k hk hR a c hac hc (fun i hi => he i (by omega))

/-- Every infinite safe signed source path has a consecutive digit clock
whose binary itinerary has at least quadratic factor complexity. -/
theorem source_quadratic_factor_complexity (u D : Nat → Int) (hs0 : Safe (u 0) (D 0))
    (h : ∀ n, Block (u n) (D n) (u (n+1)) (D (n+1))) :
    ∃ p : Nat → Nat, (∀ i, p (i+1)=digitNext u (p i)) ∧ (∀ i, p i<p (i+1)) ∧
      ∃ n0, ∀ n, n0≤n → ∃ M, n*n<4096*M ∧
        ∀ a c, a<c → c<M → ¬ (∀ i, i<n →
          mark (digitLabel u (p (2*a+i)))=mark (digitLabel u (p (2*c+i)))) := by
  obtain ⟨p,hn,hinc,hpath⟩ := source_infinite_digit_path u D hs0 h
  exact ⟨p,hn,hinc,quadratic_all_lengths hpath⟩

/-- Actual branch-29 signed raw inverse feeder paths are subject to the
same quantitative constraint, not merely abstract affine macro orbits. -/
theorem feeder_raw_quadratic_factor_complexity (a b : Nat → Int) (c : Int) (hc : 4≤c)
    (ha : a 0=29-32*c) (hb : b 0=55-64*c)
    (h : ∀ n, Raw (a n) (b n) (a (n+1)) (b (n+1))) :
    let u := fun n => cu (a (indices a b n))
    ∃ p : Nat → Nat, (∀ i, p (i+1)=digitNext u (p i)) ∧ (∀ i, p i<p (i+1)) ∧
      ∃ n0, ∀ n, n0≤n → ∃ M, n*n<4096*M ∧
        ∀ a c, a<c → c<M → ¬ (∀ i, i<n →
          mark (digitLabel u (p (2*a+i)))=mark (digitLabel u (p (2*c+i)))) := by
  dsimp only
  have hs := (feeder_infinite_mixed a b c hc ha hb h).1 0
  exact source_quadratic_factor_complexity _ _ hs
    (fun n => nextIndex_block a b h (indices a b n))

#print axioms quadratic_all_lengths
#print axioms source_quadratic_factor_complexity
#print axioms feeder_raw_quadratic_factor_complexity
end Signed429Digit
