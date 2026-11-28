import Q0CommonBlock
import Lean.Elab.Tactic.Omega

namespace BB429Q0Macro

/-- A total, strict-interior signed q0 macro path. -/
structure InfiniteStrictPath (p y : Nat → Nat) (d : Nat → Digit) : Prop where
  pstep : ∀ i, p (i+1) = p i + cost (d i)
  ystep : ∀ i, 16*y (i+1) = y i + digit (d i)*p i + offset (d i)
  interior : ∀ i, 0 < y i ∧ 3*y i < p i

private theorem finiteOfInfinite {p y : Nat → Nat} {d : Nat → Digit}
    (h : InfiniteStrictPath p y d) (N : Nat) : FiniteInterior p y d N :=
  ⟨fun i _ => h.pstep i, fun i _ => h.ystep i, fun i _ => h.interior i⟩

private theorem finite_rank_strict {p y : Nat → Nat} {d : Nat → Digit} {N : Nat}
    (h : FiniteInterior p y d N) (i j : Nat) (hij : i < j) (hj : j ≤ N) :
    p i < p j := by
  have hs := h.pstep i (by omega)
  have hm := finite_rank_mono h (i+1) j (by omega) hj
  have hc : 0 < cost (d i) := by
    cases d i <;> decide
  omega

private theorem twelve_lt_pow4 (k : Nat) (hk : 3 ≤ k) : 12 < 4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases htwo : k = 2
      · subst k
        decide
      · have hk' : 3 ≤ k := by omega
        have hp := ih hk'
        rw [Nat.pow_succ]
        omega

private theorem two_mul_lt_pow4_pred (k : Nat) (hk : 3 ≤ k) :
    2*k < 4^(k-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases htwo : k = 2
      · subst k
        decide
      · have hk' : 3 ≤ k := by omega
        have hp := ih hk'
        have hpow : 4^((k+1)-1) = 4^(k-1)*4 := by
          have hsub : (k+1)-1 = k := by omega
          rw [hsub]
          calc
            4^k = 4^((k-1)+1) := by congr 1 <;> omega
            _ = 4^(k-1)*4 := by rw [Nat.pow_succ]
        have hpos : 0 < 4^(k-1) := Nat.pow_pos (by decide)
        rw [hpow]
        omega

private theorem pow16_eq_pow4 (k : Nat) : 16^k = 4^(2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      calc
        16^(k+1) = 16^k*16 := by rw [Nat.pow_succ]
        _ = 4^(2*k)*4^2 := by
          rw [ih, show 16 = 4^2 by decide]
        _ = 4^(2*k+2) := by rw [Nat.pow_add]
        _ = 4^(2*(k+1)) := by congr 1 <;> omega

private theorem pow4_split (k : Nat) (hk : 3 ≤ k) :
    4^(2*k) = 64*4^(2*k-3) := by
  have hexp : (2*k-3)+3 = 2*k := by omega
  calc
    4^(2*k) = 4^((2*k-3)+3) := by rw [hexp]
    _ = 4^(2*k-3)*4^3 := by rw [Nat.pow_add]
    _ = 64*4^(2*k-3) := by
      rw [show 4^3 = 64 by decide, Nat.mul_comm]

/-- The rank window needed by the matching-block theorem is automatic once
the fixed initial rank is below one quarter of 16^k. -/
private theorem rank_window (p0 k : Nat) (hk : 3 ≤ k)
    (hp0 : 4*p0 < 16^k) :
    p0 + 6*(2*4^(2*k-3) + 4^k) < 16^k := by
  let z := 4^(2*k-3)
  let n := 4^k
  have hQz : 16^k = 64*z := by
    calc
      16^k = 4^(2*k) := pow16_eq_pow4 k
      _ = 64*4^(2*k-3) := pow4_split k hk
      _ = 64*z := by rfl
  have hQn : 16^k = n*n := by
    calc
      16^k = 4^(2*k) := pow16_eq_pow4 k
      _ = 4^k*4^k := by
        rw [show 2*k = k+k by omega, Nat.pow_add]
      _ = n*n := by rfl
  have h12 : 12 < n := by
    simpa [n] using twelve_lt_pow4 k hk
  have hnpos : 0 < n := by omega
  have hp0' : 16*p0 < 4*16^k := by omega
  have hm' : 16*(6*(2*z)) = 3*16^k := by
    rw [hQz]
    omega
  have hn' : 16*(6*n) < 8*16^k := by
    rw [hQn]
    have hmul := Nat.mul_lt_mul_of_pos_right h12 hnpos
    omega
  have hsum : 16*(p0 + 6*(2*z+n)) < 16*16^k := by omega
  have hresult : p0 + 6*(2*z+n) < 16^k := by omega
  simpa [z,n] using hresult

/-- Equal length-N factors at early positions would give two strict signed
paths with small positive rank gap. Depth k-1 slope packing then forces a
periodic block too long for the finite-period obstruction. -/
theorem no_early_repeat {p y : Nat → Nat} {d : Nat → Digit}
    (h : InfiniteStrictPath p y d) (k : Nat) (hk : 3 ≤ k)
    (hp0 : 4*p 0 < 16^k) (i j : Nat)
    (hj : j < 2*4^(2*k-3)) (hij : i < j)
    (heq : ∀ r, r < 4^k → d (i+r) = d (j+r)) : False := by
  let n := 4^k
  let m := 2*4^(2*k-3)
  have hpow := rank_window (p 0) k hk hp0
  have hfin : FiniteInterior p y d (j+n) := finiteOfInfinite h (j+n)
  have hjN : j ≤ j+n := Nat.le_add_right j n
  have h1 := finite_shift hfin i n (Nat.add_le_add_right (Nat.le_of_lt hij) n)
  have h2 := finite_shift hfin j n (Nat.le_refl _)
  have h2' : FiniteInterior (fun r => p (j+r)) (fun r => y (j+r))
      (fun r => d (i+r)) n := by
    constructor
    · intro r hr
      have hs := h2.pstep r hr
      rw [← heq r hr] at hs
      exact hs
    · intro r hr
      have hs := h2.ystep r hr
      rw [← heq r hr] at hs
      exact hs
    · intro r hr
      exact h2.interior r hr
  have hgap : p i < p j := finite_rank_strict hfin i j hij hjN
  have hupper := finite_rank_upper hfin (j+n) (Nat.le_refl _)
  have hP : p (j+n) ≤ p 0 + 6*(m+n) := by omega
  have hsum : i+(j-i)=j := by omega
  have hshiftBound : i+(j-i) ≤ j+n := by rw [hsum]; exact hjN
  have hshift := finite_shift hfin i (j-i) hshiftBound
  have hupperL := finite_rank_upper hshift (j-i) (Nat.le_refl _)
  rw [hsum] at hupperL
  simp [Nat.add_zero] at hupperL
  have hL : p j-p i ≤ 6*(m-1) := by omega
  have hpow16 : 16^(k-1) = 4^(2*k-3)*4 := by
    calc
      16^(k-1) = 4^(2*(k-1)) := pow16_eq_pow4 (k-1)
      _ = 4^(2*k-3+1) := by congr 1 <;> omega
      _ = 4^(2*k-3)*4 := by rw [Nat.pow_succ]
  have hzpos : 0 < 4^(2*k-3) := Nat.pow_pos (by decide)
  have hden : p j-p i < 3*16^(k-1) := by
    rw [hpow16]
    dsimp [m] at hL
    omega
  have hdiv : (p j-p i)/(3*16^(k-1)) = 0 := Nat.div_eq_of_lt hden
  have hcommon := common_block_bound (P := p 0+6*(m+n)) (t := k)
      (hdepth := k-1) h1 h2' hgap hP hpow
  have hcommon' : n < max (k+(k-1)+4^(k-1)) (2*k+3*4^(k-1)) := by
    simpa [n, Nat.zero_add, hdiv] using hcommon
  have hsmall := two_mul_lt_pow4_pred k hk
  have hpow4 : 4^k = 4^(k-1)*4 := by
    calc
      4^k = 4^((k-1)+1) := by congr 1 <;> omega
      _ = 4^(k-1)*4 := by rw [Nat.pow_succ]
  have hfirst : k+(k-1)+4^(k-1) < 4^k := by
    rw [hpow4]
    omega
  have hsecond : 2*k+3*4^(k-1) < 4^k := by
    rw [hpow4]
    omega
  have hab : k+(k-1)+4^(k-1) ≤ 2*k+3*4^(k-1) := by omega
  have hmax : max (k+(k-1)+4^(k-1)) (2*k+3*4^(k-1)) < 4^k := by
    rw [Nat.max_eq_right hab]
    exact hsecond
  change 4^k < max (k+(k-1)+4^(k-1)) (2*k+3*4^(k-1)) at hcommon'
  omega

/-- The length-N factor beginning at i is its exact N-digit window. -/
def lengthFactor (d : Nat → Digit) (N i : Nat) : Fin N → Digit :=
  fun r => d (i+r.val)

/-- For N=4^k, the first N^2/32 factors are pairwise distinct whenever
the initial rank is below 16^k/4. This is a formal quadratic-complexity
bound for every infinite strict-interior q0 macro path. -/
theorem initial_factor_injective {p y : Nat → Nat} {d : Nat → Digit}
    (h : InfiniteStrictPath p y d) (k : Nat) (hk : 3 ≤ k)
    (hp0 : 4*p 0 < 16^k) :
    Function.Injective
      (fun i : Fin (2*4^(2*k-3)) => lengthFactor d (4^k) i.val) := by
  intro i j heq
  apply Fin.ext
  apply Classical.byContradiction
  intro hneVal
  by_cases hij : i.val < j.val
  · have hrepeat : ∀ r, r < 4^k → d (i.val+r) = d (j.val+r) := by
      intro r hr
      have hh := congrFun heq ⟨r,hr⟩
      simpa [lengthFactor] using hh
    exact no_early_repeat h k hk hp0 i.val j.val j.isLt hij hrepeat
  · have hji : j.val < i.val := by omega
    have hrepeat : ∀ r, r < 4^k → d (j.val+r) = d (i.val+r) := by
      intro r hr
      have hh := congrFun heq ⟨r,hr⟩
      simpa [lengthFactor] using hh.symm
    exact no_early_repeat h k hk hp0 j.val i.val i.isLt hji hrepeat



/-- Once a length-4^k prefix distinguishes two starting positions, every
longer factor at those positions is distinguished as well. -/
theorem longer_factor_injective {p y : Nat → Nat} {d : Nat → Digit}
    (h : InfiniteStrictPath p y d) (k n : Nat) (hk : 3 ≤ k)
    (hp0 : 4*p 0 < 16^k) (hn : 4^k ≤ n) :
    Function.Injective
      (fun i : Fin (2*4^(2*k-3)) => lengthFactor d n i.val) := by
  intro i j heq
  have hprefix : lengthFactor d (4^k) i.val = lengthFactor d (4^k) j.val := by
    funext r
    have hrn : r.val < n := by omega
    have hh := congrFun heq ⟨r.val,hrn⟩
    simpa [lengthFactor] using hh
  exact initial_factor_injective h k hk hp0 hprefix


/-- Choose a power of 16 at the sharp factor-four scale around L/12.
This is proved by strong induction, avoiding a non-core least-witness operator. -/
private theorem pow16_bracket (L : Nat) (hL : 0 < L) :
    ∃ h, L < 12*16^h ∧ 3*16^h ≤ 4*L := by
  induction L using Nat.strong_induction_on generalizing hL with
  | h L ih =>
      by_cases hsmall : L < 12
      · refine ⟨0, ?_, ?_⟩
        · simp
          omega
        · simp
          omega
      · by_cases hmid : L < 16
        · refine ⟨1, ?_, ?_⟩
          · simp
            omega
          · simp
            omega
        · have hdivpos : 0 < L/16 := by omega
          have hdivlt : L/16 < L := by omega
          obtain ⟨h, hh1, hh2⟩ := ih (L/16) hdivlt hdivpos
          have hdiv : 16*(L/16) ≤ L := by
            have := Nat.div_mul_le_self L 16
            simpa [Nat.mul_comm] using this
          have hquot : L/16+1 ≤ 12*16^h := by omega
          have hmul : 16*(L/16+1) ≤ 16*(12*16^h) :=
            Nat.mul_le_mul_left 16 hquot
          have hdivup : L < 16*(L/16+1) := by omega
          refine ⟨h+1, ?_, ?_⟩
          · calc
              L < 16*(L/16+1) := hdivup
              _ ≤ 16*(12*16^h) := hmul
              _ = 12*16^(h+1) := by rw [Nat.pow_succ]; ac_rfl
          · calc
              3*16^(h+1) = 16*(3*16^h) := by rw [Nat.pow_succ]; ac_rfl
              _ ≤ 16*(4*(L/16)) := Nat.mul_le_mul_left 16 hh2
              _ = 4*(16*(L/16)) := by ac_rfl
              _ ≤ 4*L := Nat.mul_le_mul_left 4 hdiv

#print axioms pow16_bracket



private theorem pow16_mono (a b : Nat) (hab : a ≤ b) : 16^a ≤ 16^b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      exact Nat.le_refl _
  | succ b ih =>
      by_cases hab' : a ≤ b
      · have hp := ih hab'
        rw [Nat.pow_succ]
        omega
      · have ha : a = b+1 := by omega
        subst a
        exact Nat.le_refl _

/-- The rank-window hypothesis is eventually automatic, with an explicit
threshold k₀=4p₀+3. Hence every infinite strict-interior q0 path has the
quadratic factor lower bound at every sufficiently large power-of-four
length, not merely along an unspecified subsequence. -/
theorem initial_factor_injective_eventually {p y : Nat → Nat} {d : Nat → Digit}
    (h : InfiniteStrictPath p y d) :
    ∃ k₀, ∀ k, k₀ ≤ k →
      Function.Injective
        (fun i : Fin (2*4^(2*k-3)) => lengthFactor d (4^k) i.val) := by
  let k₀ := 4*p 0+3
  have hk₀ : 3 ≤ k₀ := by omega
  have hpow₀ : 4*p 0 < 16^k₀ := by
    have hlt : k₀ < 16^k₀ :=
      Nat.lt_pow_self (a := 16) (n := k₀) (by decide)
    dsimp [k₀] at hlt ⊢
    omega
  refine ⟨k₀, ?_⟩
  intro k hk
  have hk3 : 3 ≤ k := by omega
  have hpow : 4*p 0 < 16^k := by
    have hle := pow16_mono k₀ k hk
    omega
  exact initial_factor_injective h k hk3 hpow

#print axioms initial_factor_injective_eventually
#print axioms longer_factor_injective

#print axioms no_early_repeat
#print axioms initial_factor_injective

end BB429Q0Macro
