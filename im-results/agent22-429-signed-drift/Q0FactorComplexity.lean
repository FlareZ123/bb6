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


/-- Computably select a power of 16 at the sharp factor-four scale
around L/12. The recursion divides L by 16 at each step. -/
private def pow16Bracket (L : Nat) (hL : 0 < L) :
    {h : Nat // L < 12*16^h ∧ 3*16^h ≤ 4*L} :=
  if hsmall : L < 12 then
    ⟨0, by simp; omega⟩
  else if hmid : L < 16 then
    ⟨1, by simp; omega⟩
  else
    let h' := pow16Bracket (L/16) (by omega)
    ⟨h'.val+1, by
      have hdiv : 16*(L/16) ≤ L := by
        have hd := Nat.div_mul_le_self L 16
        simpa [Nat.mul_comm] using hd
      have hquot : L/16+1 ≤ 12*16^h'.val := by omega
      have hdivup : L < 16*(L/16+1) := by omega
      constructor
      · calc
          L < 16*(L/16+1) := hdivup
          _ ≤ 16*(12*16^h'.val) := Nat.mul_le_mul_left 16 hquot
          _ = 12*16^(h'.val+1) := by rw [Nat.pow_succ]; ac_rfl
      · calc
          3*16^(h'.val+1) = 16*(3*16^h'.val) := by rw [Nat.pow_succ]; ac_rfl
          _ ≤ 16*(4*(L/16)) := Nat.mul_le_mul_left 16 h'.property.2
          _ = 4*(16*(L/16)) := by ac_rfl
          _ ≤ 4*L := Nat.mul_le_mul_left 4 hdiv
    ⟩
termination_by L
decreasing_by omega

/-- There is always a power 16 at the sharp factor-four scale around L/12. -/
private theorem pow16_bracket (L : Nat) (hL : 0 < L) :
    ∃ h, L < 12*16^h ∧ 3*16^h ≤ 4*L := by
  let h := pow16Bracket L hL
  exact ⟨h.val, h.property⟩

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


/-- Bracket a positive integer between consecutive powers of four. -/
private def pow4Bracket (N : Nat) (hN : 0 < N) :
    {k : Nat // 4^k ≤ N ∧ N < 4^(k+1)} :=
  if hsmall : N < 4 then
    ⟨0, by
      simp
      omega
    ⟩
  else
    let r := pow4Bracket (N / 4) (by omega)
    ⟨r.val + 1, by
      have hdiv : 4 * (N / 4) ≤ N := by
        have hh := Nat.div_mul_le_self N 4
        nlinarith [hh]
      have hdecomp : N % 4 + 4 * (N / 4) = N := by
        have hh := Nat.mod_add_div N 4
        nlinarith [hh]
      have hrem : N % 4 < 4 := Nat.mod_lt N (by decide)
      constructor
      · calc
          4^(r.val+1) = 4*4^r.val := by rw [Nat.pow_succ]; ring
          _ ≤ 4*(N/4) := Nat.mul_le_mul_left 4 r.property.1
          _ ≤ N := hdiv
      · have hquot : N/4+1 ≤ 4^(r.val+1) :=
          Nat.succ_le_of_lt r.property.2
        have hmul := Nat.mul_le_mul_left 4 hquot
        have hupper : N < 4*(N/4+1) := by omega
        calc
          N < 4*(N/4+1) := hupper
          _ ≤ 4*4^(r.val+1) := hmul
          _ = 4^(r.val+2) := by rw [Nat.pow_succ]; ring
    ⟩
termination_by N
decreasing_by omega

private theorem pow4_mono (a b : Nat) (hab : a ≤ b) : 4^a ≤ 4^b := by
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

private theorem pow4_square_eq_pow16 (k : Nat) : (4^k)^2 = 16^k := by
  rw [pow_two, ← Nat.pow_add, show k+k=2*k by omega]
  exact (pow16_eq_pow4 k).symm

private theorem pow4_ge_cube (k : Nat) (hk : 4 ≤ k) : k^3 ≤ 4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hbase : k = 3
      · subst k
        norm_num
      · have hk' : 4 ≤ k := by omega
        have hp := ih hk'
        have hscale : 4*(k+1) ≤ 5*k := by omega
        have hsq : (4*(k+1))^2 ≤ (5*k)^2 :=
          Nat.mul_le_mul hscale hscale
        have hcube : (4*(k+1))^3 ≤ (5*k)^3 :=
          Nat.mul_le_mul hsq hscale
        have hstep : (k+1)^3 ≤ 4*k^3 := by
          nlinarith [hcube]
        rw [Nat.pow_succ]
        calc
          (k+1)^3 ≤ 4*k^3 := hstep
          _ ≤ 4*4^k := Nat.mul_le_mul_left 4 hp
          _ = 4^(k+1) := by rw [Nat.pow_succ]; ring

private def sharpWindow (m N : Nat) : Nat :=
  (2*(m-1)*N^2)/(225*m)

/-- The sharp rational prefix window is always no larger than N^2. -/
private theorem sharpWindow_le_sq (m N : Nat) (hm : 2 ≤ m) :
    sharpWindow m N ≤ N^2 := by
  have hcoeff : 2*(m-1) ≤ 225*m := by omega
  have hnum : 2*(m-1)*N^2 ≤ N^2*(225*m) := by nlinarith
  have hdiv : (2*(m-1)*N^2)/(225*m)*(225*m) ≤ 2*(m-1)*N^2 :=
    Nat.div_mul_le_self _ _
  have hmul : sharpWindow m N*(225*m) ≤ N^2*(225*m) := by
    dsimp [sharpWindow]
    nlinarith [hdiv, hnum]
  by_contra hn
  have hlt : N^2 < sharpWindow m N := by omega
  have hpos : 0 < 225*m := by omega
  have hmul' := Nat.mul_lt_mul_of_pos_right hlt hpos
  nlinarith [hmul, hmul']

/-- The all-depth four-adic choice gives the sharp quadratic estimate
12 B^2 ≤ 25 L for B=4^h(floor(L/(3*16^h))+1). -/
private theorem sharp_B_sq (L h : Nat)
    (hlo : L < 12*16^h) (hhi : 3*16^h ≤ 4*L) :
    12*(4^h*(L/(3*16^h)+1))^2 ≤ 25*L := by
  let u := 4^h
  let B := u*(L/(3*(u*u))+1)
  have hu2 : u*u = 16^h := by
    dsimp [u]
    calc
      4^h*4^h = 4^(h+h) := by rw [← Nat.pow_add]
      _ = 4^(2*h) := by congr 1 <;> omega
      _ = 16^h := (pow16_eq_pow4 h).symm
  have hlo' : L < 12*(u*u) := by simpa [hu2] using hlo
  have hhi' : 3*(u*u) ≤ 4*L := by simpa [hu2] using hhi
  have hdiv : (L/(3*(u*u)))*(3*(u*u)) ≤ L :=
    Nat.div_mul_le_self _ _
  have hlin : 3*u*B ≤ 3*(u*u)+L := by
    dsimp [B]
    nlinarith [hdiv]
  let A := 12*(u*u)-L
  let C := 4*L-3*(u*u)
  have hA : L+A = 12*(u*u) := by
    dsimp [A]
    exact Nat.add_sub_of_le (by omega)
  have hC : 3*(u*u)+C = 4*L := by
    dsimp [C]
    exact Nat.add_sub_of_le (by omega)
  have hprod : 0 ≤ A*C := Nat.zero_le _
  have hpoly : 4*(3*(u*u)+L)^2 ≤ 75*L*(u*u) := by
    nlinarith [hprod, hA, hC]
  have hsq : (3*u*B)*(3*u*B) ≤
      (3*(u*u)+L)*(3*(u*u)+L) :=
    Nat.mul_le_mul hlin hlin
  have h36 : 36*(u*u)*(B*B) ≤ 75*L*(u*u) := by
    calc
      36*(u*u)*(B*B) = 4*((3*u*B)*(3*u*B)) := by ring
      _ ≤ 4*((3*(u*u)+L)*(3*(u*u)+L)) :=
        Nat.mul_le_mul_left 4 hsq
      _ ≤ 75*L*(u*u) := by nlinarith [hpoly]
  have hfinal : 12*(B*B) ≤ 25*L := by
    by_contra hn
    have hlt : 25*L < 12*(B*B) := by omega
    have hpos : 0 < 3*(u*u) := by positivity
    have hm := Nat.mul_lt_mul_of_pos_left hlt hpos
    nlinarith [h36, hm]
  simpa [B, u, hu2] using hfinal

/-- A repeated length-N factor among the first floor(2(m-1)N^2/(225m))+1
positions contradicts the all-depth matching-block bound once N is large. -/
private theorem sharp_no_early_repeat
    {p y : Nat → Nat} {d : Nat → Digit}
    (h : InfiniteStrictPath p y d)
    (m N k : Nat) (hm : 2 ≤ m) (hk : 4 ≤ k)
    (hkm : 4*m ≤ k) (hpk : p 0 ≤ k)
    (hNlo : 4^k ≤ N) (hNhi : N < 4^(k+1))
    (i j : Nat) (hj : j ≤ sharpWindow m N) (hij : i < j)
    (heq : ∀ r, r < N → d (i+r) = d (j+r)) : False := by
  let M := sharpWindow m N
  let hfin := finiteOfInfinite h (j+N)
  have hjN : j ≤ j+N := by omega
  have h1 := finite_shift hfin i N (by omega)
  have h2 := finite_shift hfin j N (by omega)
  have h2' : FiniteInterior (fun r => p (j+r)) (fun r => y (j+r))
      (fun r => d (i+r)) N := by
    constructor
    · intro r hr
      have hs := h2.pstep r hr
      rw [← heq r hr] at hs
      exact hs
    · intro r hr
      have hs := h2.ystep r hr
      rw [← heq r hr] at hs
      exact hs
    · exact h2.interior
  have hgap : p i < p j := finite_rank_strict hfin i j hij (by omega)
  let L := p j-p i
  have hLpos : 0 < L := by dsimp [L]; omega
  have hshift := finite_shift hfin i (j-i) (by omega)
  have hupperL := finite_rank_upper hshift (j-i) (Nat.le_refl _)
  have hsum : i+(j-i)=j := by omega
  rw [hsum] at hupperL
  simp only [Nat.add_zero] at hupperL
  have hM : M ≤ N^2 := sharpWindow_le_sq m N hm
  have hNpos : 0 < N := by omega
  have hNleN2 : N ≤ N^2 := by nlinarith
  have hLle : L ≤ 6*M := by
    dsimp [L, M]
    omega
  have hsq := Nat.mul_lt_mul hNhi hNhi
  have hpowEq : (4^(k+1))^2 = 16*16^k := by
    calc
      (4^(k+1))^2 = (4^k*4)^2 := by rw [Nat.pow_succ]
      _ = (4^k)^2*16 := by ring
      _ = 16^k*16 := by rw [pow4_square_eq_pow16]
      _ = 16*16^k := by ring
  have hN2 : N^2 < 16*16^k := by
    simpa [pow_two, hpowEq] using hsq
  have hp0lt : p 0 < 16^k := by
    have hlt := Nat.lt_pow_self (a := 16) (n := k) (by decide)
    omega
  let P := p 0+6*(M+N)
  have hMplus : M+N ≤ 2*N^2 := by omega
  have hPsmall : P < 193*16^k := by
    dsimp [P]
    nlinarith [hMplus, hN2, hp0lt]
  have hlarge : 193*16^k < 16^(k+4) := by
    calc
      193*16^k < 16^4*16^k := by norm_num
      _ = 16^(4+k) := by rw [← Nat.pow_add]
      _ = 16^(k+4) := by congr 1 <;> omega
  have hPpow : P < 16^(k+4) := lt_trans hPsmall hlarge
  have hP : p (j+N) ≤ P := by
    have hu := finite_rank_upper hfin (j+N) (Nat.le_refl _)
    dsimp [P, M]
    omega
  let H := pow16Bracket L hLpos
  let hdepth := H.val
  have hdepthlo : L < 12*16^hdepth := H.property.1
  have hdepthhi : 3*16^hdepth ≤ 4*L := H.property.2
  have hdepthBound : hdepth ≤ k+1 := by
    by_contra hn
    have hge : k+2 ≤ hdepth := by omega
    have hmono := pow16_mono (k+2) hdepth hge
    have hpow16eq : 16^(k+2) = 256*16^k := by
      calc
        16^(k+2) = 16^(2+k) := by congr 1 <;> omega
        _ = 16^2*16^k := by rw [← Nat.pow_add]
        _ = 256*16^k := by norm_num
    have hdepthUpper : 3*16^hdepth ≤ 24*N^2 := by
      calc
        3*16^hdepth ≤ 4*L := hdepthhi
        _ ≤ 4*(6*M) := Nat.mul_le_mul_left 4 hLle
        _ = 24*M := by ring
        _ ≤ 24*N^2 := Nat.mul_le_mul_left 24 hM
    nlinarith [hmono, hpow16eq, hdepthUpper, hN2]
  let B := 4^hdepth*(L/(3*16^hdepth)+1)
  have hBsq : 12*(B*B) ≤ 25*L := by
    simpa [B] using sharp_B_sq L hdepth hdepthlo hdepthhi
  have hMdiv : M*(225*m) ≤ 2*(m-1)*N^2 := by
    dsimp [M, sharpWindow]
    exact Nat.div_mul_le_self _ _
  have hBscaled : 9*m*(B*B) ≤ (m-1)*N^2 := by
    have h1 := Nat.mul_le_mul_left (3*m) hBsq
    have h2 := Nat.mul_le_mul_left (75*m) hLle
    have h3 := Nat.mul_le_mul_left 2 hMdiv
    have hchain : 36*m*(B*B) ≤ 4*(m-1)*N^2 := by
      nlinarith [h1, h2, h3]
    by_contra hn
    have hlt : (m-1)*N^2 < 9*m*(B*B) := by omega
    have hmul := Nat.mul_lt_mul_left 4 hlt
    nlinarith [hchain, hmul]
  have hcoef : 4*m*(m-1) ≤ (2*m-1)^2 := by nlinarith
  have hleft := Nat.mul_le_mul_left (4*m) hBscaled
  have hright := Nat.mul_le_mul_right (N^2) hcoef
  have hBscaled' : 36*m^2*(B*B) ≤ (2*m-1)^2*N^2 := by
    nlinarith [hleft, hright]
  have hBlin : 6*m*B ≤ (2*m-1)*N := by
    by_contra hn
    have hlt : (2*m-1)*N < 6*m*B := by omega
    have hsq' := Nat.mul_lt_mul hlt hlt
    nlinarith [hBscaled', hsq']
  have hinner : 3*k+9 < 2*k^2 := by
    nlinarith [sq_nonneg (k-4)]
  have hpolyK : k*(3*k+9) < 2*k^3 := by
    have hkpos : 0 < k := by omega
    have htmp := Nat.mul_lt_mul_of_pos_left hinner hkpos
    nlinarith [htmp]
  have hprodK := Nat.mul_le_mul_right (3*k+9) hkm
  have hsmall : 2*m*(3*k+9) < k^3 := by
    nlinarith [hprodK, hpolyK]
  have htime : 2*m*(2*(k+4)+hdepth) < N := by
    have hcoeff : 2*(k+4)+hdepth ≤ 3*k+9 := by omega
    have hmul := Nat.mul_le_mul_left (2*m) hcoeff
    exact lt_of_le_of_lt hmul (lt_of_lt_of_le hsmall hNlo)
  let t := k+4
  have hcommon := common_block_bound (P:=P) (t:=t) (hdepth:=hdepth)
      h1 h2' hgap hP hPpow
  have hcommon' : N < max (t+hdepth+B) (2*t+3*B) := by
    simpa [L, B, t] using hcommon
  have htime' : 2*m*(2*t+hdepth) < N := by
    simpa [t] using htime
  have hsumBound : 2*m*(2*t+hdepth+3*B) < 2*m*N := by
    nlinarith [htime', hBlin]
  have hbound : 2*t+hdepth+3*B < N := by
    by_contra hn
    have hge : N ≤ 2*t+hdepth+3*B := by omega
    have hmul := Nat.mul_le_mul_left (2*m) hge
    nlinarith [hsumBound, hmul]
  have hmax : max (t+hdepth+B) (2*t+3*B) ≤ 2*t+hdepth+3*B := by
    apply Nat.max_le.mpr
    constructor <;> omega
  have : N < N := lt_of_lt_of_le hcommon' (le_trans hmax (Nat.le_of_lt hbound))
  omega

/-- Sharp asymptotic prefix separation: for every m≥2, the first
floor(2(m-1)N^2/(225m))+1 length-N factors are distinct for all
sufficiently large N. In particular the factor-complexity liminf is
at least 2/225. -/
theorem sharp_factor_injective {p y : Nat → Nat} {d : Nat → Digit}
    (h : InfiniteStrictPath p y d) (m : Nat) (hm : 2 ≤ m) :
    ∃ N₀, ∀ N, N₀ ≤ N →
      Function.Injective
        (fun i : Fin (sharpWindow m N + 1) => lengthFactor d N i.val) := by
  let K := p 0+4*m+10
  refine ⟨4^K, ?_⟩
  intro N hN
  have hNpos : 0 < N := by
    have hp : 0 < 4^K := Nat.pow_pos (by decide)
    omega
  let cert := pow4Bracket N hNpos
  let k := cert.val
  have hklo : 4^k ≤ N := cert.property.1
  have hkhi : N < 4^(k+1) := cert.property.2
  have hkK : K ≤ k := by
    by_contra hn
    have hklt : k+1 ≤ K := by omega
    have hmono := pow4_mono (k+1) K hklt
    have hNlt : N < 4^K := lt_of_lt_of_le hkhi hmono
    omega
  have hk4 : 4 ≤ k := by dsimp [K] at hkK; omega
  have hkm : 4*m ≤ k := by dsimp [K] at hkK; omega
  have hpk : p 0 ≤ k := by dsimp [K] at hkK; omega
  intro i j heq
  apply Fin.ext
  apply Classical.byContradiction
  intro hneq
  by_cases hij : i.val < j.val
  · have hj : j.val ≤ sharpWindow m N := by omega
    have hrepeat : ∀ r, r < N → d (i.val+r) = d (j.val+r) := by
      intro r hr
      have hh := congrFun heq ⟨r,hr⟩
      simpa [lengthFactor] using hh
    exact sharp_no_early_repeat h m N k hm hk4 hkm hpk hklo hkhi
      i.val j.val hj hij hrepeat
  · have hji : j.val < i.val := by omega
    have hi : i.val ≤ sharpWindow m N := by omega
    have hrepeat : ∀ r, r < N → d (j.val+r) = d (i.val+r) := by
      intro r hr
      have hh := congrFun heq ⟨r,hr⟩
      simpa [lengthFactor] using hh.symm
    exact sharp_no_early_repeat h m N k hm hk4 hkm hpk hklo hkhi
      j.val i.val hi hji hrepeat

#print axioms sharp_factor_injective
