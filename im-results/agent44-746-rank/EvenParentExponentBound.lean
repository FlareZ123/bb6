import LevelDeficitDynamics

set_option maxHeartbeats 0

/-!
A logarithmic valuation cutoff forced by the exact even-parent history join.

For an even parent at level K, the predecessor residual r lies in
[K+2, 2K+3]. Writing r+1 = 2^m*q with q odd gives
2^m ≤ 2K+4 and q ≤ 2K+3. If the level-K entry deficit is
D0 = 2^m*D = 4*2^K+1+r, then
D = 2^(K+2-m)+q.

At the later odd exit, the source parameter P=2^t*d satisfies
2*P + D = 16*2^K+2K+5. The theorem below proves the new bound
2^t ≤ K+2. This is a necessary-condition result for the even-parent
history arm; it does not assert that such a root history exists or
exclude a fatal hit.
-/

namespace CascadeLevelDeficit

private theorem pow_two_dvd_pow_two (m n : Nat) (hmn : m ≤ n) :
    2^m ∣ 2^n := by
  refine ⟨2^(n-m), ?_⟩
  calc
    2^n = 2^(m+(n-m)) := by congr 1; omega
    _ = 2^m*2^(n-m) := by rw [Nat.pow_add]

private theorem dyadic_factor_remainder_bound
    (a t P E C d : Nat)
    (hEpos : 0 < E)
    (hEsmall : E < 2^a)
    (hPdecomp : P = 2^a*C+E)
    (hPval : P = 2^t*d) :
    2^t ≤ E := by
  have hdivP : 2^t ∣ P := ⟨d, hPval⟩
  by_cases hat : a ≤ t
  · have hpow := pow_two_dvd_pow_two a t hat
    have hdiv := Nat.dvd_trans hpow hdivP
    have hmodP : P % 2^a = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hmodA : (2^a*C) % 2^a = 0 := by simp [Nat.mul_mod]
    have hEself : E % 2^a = E := Nat.mod_eq_of_lt hEsmall
    have hmod : P % 2^a = E := by
      rw [hPdecomp, Nat.add_mod, hmodA]
      simpa using hEself
    rw [hmodP] at hmod
    omega
  · have hta : t ≤ a := by omega
    by_cases hle : 2^t ≤ E
    · exact hle
    · have hElt : E < 2^t := by omega
      have hpow := pow_two_dvd_pow_two t a hta
      have hmodBase : 2^a % 2^t = 0 := Nat.mod_eq_zero_of_dvd hpow
      have hmodTerm : (2^a*C) % 2^t = 0 := by
        rw [Nat.mul_mod, hmodBase]
        simp
      have hmodP : P % 2^t = 0 := Nat.mod_eq_zero_of_dvd hdivP
      have hmod : P % 2^t = E % 2^t := by
        rw [hPdecomp, Nat.add_mod, hmodTerm]
        simp
      have hEzero : E % 2^t = 0 := by omega
      have hEself : E % 2^t = E := Nat.mod_eq_of_lt hElt
      rw [hEself] at hEzero
      omega

private theorem pow_two_gt_square (K : Nat) (hK : 7 ≤ K) :
    (K+2)*(K+2) < 2^K := by
  induction K with
  | zero => omega
  | succ K ih =>
      by_cases hK' : 7 ≤ K
      · let x := K+2
        have hxsub : 1 ≤ x-2 := by dsimp [x]; omega
        have hxpos : 1 ≤ x := by dsimp [x]; omega
        have hxmul : x ≤ x*(x-2) := by
          have h := Nat.mul_le_mul_left x hxsub
          simpa using h
        have hdecomp : x*x = x*(x-2)+2*x := by
          have hx : x = (x-2)+2 := by omega
          calc
            x*x = x*((x-2)+2) := by congr 1
            _ = x*(x-2)+x*2 := by rw [Nat.mul_add]
            _ = x*(x-2)+2*x := by ac_rfl
        have h1 : (x+1)*x = x*x+x := by
          rw [Nat.add_mul]
          simp
        have h2 : (x+1)*1 = x+1 := by simp
        have hsq : (x+1)*(x+1) = x*x+2*x+1 := by
          calc
            (x+1)*(x+1) = (x+1)*x+(x+1)*1 := by rw [Nat.mul_add]
            _ = x*x+2*x+1 := by rw [h1, h2]; omega
        have hthree : 3*x ≤ x*x := by
          calc
            3*x = x+2*x := by omega
            _ ≤ x*(x-2)+2*x := Nat.add_le_add_right hxmul (2*x)
            _ = x*x := hdecomp.symm
        have hnext : (x+1)*(x+1) ≤ 2*(x*x) := by
          rw [hsq]
          omega
        have hp := ih hK'
        have hmul := (Nat.mul_lt_mul_left (by decide : 0 < 2)).2 hp
        have hKstep : (K+3)*(K+3) ≤ 2*((K+2)*(K+2)) := by
          simpa [x] using hnext
        calc
          (K+3)*(K+3) ≤ 2*((K+2)*(K+2)) := hKstep
          _ < 2*(2^K) := hmul
          _ = 2^K*2 := by ac_rfl
          _ = 2^(K+1) := by rw [Nat.pow_succ]
      · have hK6 : K = 6 := by omega
        subst K
        decide

private theorem pow_two_gap (K m : Nat)
    (hK : 7 ≤ K)
    (hm : m ≤ K)
    (hmPow : 2^m ≤ 2*K+4) :
    K+2 < 2^(K+1-m) := by
  have hsq := pow_two_gt_square K hK
  have hprod : (2*K+4)*(K+2) < 2^(K+1) := by
    have hcoef : 2*K+4 = 2*(K+2) := by omega
    rw [hcoef, Nat.pow_succ]
    have hmul := (Nat.mul_lt_mul_right (by decide : 0 < 2)).2 hsq
    calc
      2*(K+2)*(K+2) = (K+2)*(K+2)*2 := by ac_rfl
      _ < 2^K*2 := hmul
  have hpow : 2^m*2^(K+1-m) = 2^(K+1) := by
    calc
      2^m*2^(K+1-m) = 2^(m+(K+1-m)) := by rw [← Nat.pow_add]
      _ = 2^(K+1) := by congr 1; omega
  by_cases hle : 2^(K+1-m) ≤ K+2
  · have hmul1 := Nat.mul_le_mul_left (2^m) hle
    have hmul2 := Nat.mul_le_mul_right (K+2) hmPow
    omega
  · omega

/-- The even-parent residual interval forces the dyadic quotient and
odd quotient into the stated logarithmic range. -/
theorem even_parent_history_bounds
    (K r m q : Nat)
    (hK : 7 ≤ K)
    (hrlo : K+2 ≤ r)
    (hrhi : r ≤ 2*K+3)
    (hfactor : r+1 = 2^m*q)
    (hqOdd : q%2 = 1) :
    m ≤ K ∧ 2^m ≤ 2*K+4 ∧ q ≤ 2*K+3 := by
  have hqpos : 1 ≤ q := by omega
  have hpowpos : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
  have hfactor' : 2^m*q = r+1 := hfactor.symm
  have hmBound : 2^m ≤ r+1 := by
    have h := Nat.mul_le_mul_left (2^m) hqpos
    simpa [hfactor'] using h
  have hqBound' : q ≤ r+1 := by
    have h := Nat.mul_le_mul_right q hpowpos
    simpa [hfactor'] using h
  have hmPow : 2^m ≤ 2*K+4 := by omega
  have hqBound : q ≤ 2*K+3 := by
    by_cases hle : q ≤ 2*K+3
    · exact hle
    · have heq : q = 2*K+4 := by omega
      rw [heq] at hqOdd
      omega
  have hlarge : 2*K+4 < 2^(K+1) := by
    have hsq := pow_two_gt_square K hK
    have hmul := (Nat.mul_lt_mul_left (by decide : 0 < 2)).2 hsq
    have hmul' : 2*(K+2)*(K+2) < 2^K*2 := by
      calc
        2*(K+2)*(K+2) = 2*((K+2)*(K+2)) := by ac_rfl
        _ < 2*2^K := hmul
        _ = 2^K*2 := by ac_rfl
    have hcoef : 2*K+4 = 2*(K+2) := by omega
    have hpos : 1 ≤ K+2 := by omega
    have hsmall : 2*(K+2) ≤ 2*(K+2)*(K+2) := by
      have h := Nat.mul_le_mul_left (2*(K+2)) hpos
      simpa using h
    calc
      2*K+4 = 2*(K+2) := hcoef
      _ ≤ 2*(K+2)*(K+2) := hsmall
      _ < 2^K*2 := hmul'
      _ = 2^(K+1) := by rw [Nat.pow_succ]
  have hmLt : 2^m < 2^(K+1) := by omega
  have hm : m ≤ K := by
    by_cases hle : m ≤ K
    · exact hle
    · have hge : K+1 ≤ m := by omega
      have hmono : 2^(K+1) ≤ 2^m :=
        Nat.pow_le_pow_right (by decide) hge
      omega
  exact ⟨hm, hmPow, hqBound⟩

/-- In the even-parent history arm, every later odd-exit source
parameter P=2^t*d has 2^t ≤ K+2.

The hypotheses are the exact joined identities:
* r is the K-1 even-parent residual;
* r+1=2^m*q with q odd;
* D=2^(K+2-m)+q is the post-m-even-reset deficit at level K;
* 2P+D=16*2^K+2K+5 is the odd-reset source equation.
-/
theorem even_parent_odd_exit_exponent_bound
    (K m q D P t d : Nat)
    (hK : 7 ≤ K)
    (hm : m ≤ K)
    (hmPow : 2^m ≤ 2*K+4)
    (hqOdd : q%2 = 1)
    (hqBound : q ≤ 2*K+3)
    (hD : D = 2^(K+2-m)+q)
    (hP : 2*P+D = 16*2^K+2*K+5)
    (hPval : P = 2^t*d) :
    2^t ≤ K+2 ∧ t+m ≤ K := by
  let a : Nat := K+1-m
  let E : Nat := (2*K+5-q)/2
  let C : Nat := 2^(m+2)-1
  have hqpos : 1 ≤ q := by omega
  have hE2 : 2*E = 2*K+5-q := by
    dsimp [E]
    have hpar : (2*K+5-q)%2 = 0 := by omega
    omega
  have hEpos : 0 < E := by
    dsimp [E]
    omega
  have hEupper : E ≤ K+2 := by
    dsimp [E]
    omega
  have hGap : K+2 < 2^a := by
    dsimp [a]
    exact pow_two_gap K m hK hm hmPow
  have hShift : 2^(K+2-m) = 2*2^a := by
    dsimp [a]
    have hexp : K+2-m = (K+1-m)+1 := by omega
    rw [hexp, Nat.pow_succ]
    ac_rfl
  have hPowFactor : 2^(K+3) = 2^a*2^(m+2) := by
    dsimp [a]
    calc
      2^(K+3) = 2^((K+1-m)+(m+2)) := by congr 1; omega
      _ = 2^(K+1-m)*2^(m+2) := by rw [Nat.pow_add]
  have h8 : 8*2^K = 2^(K+3) := by
    calc
      8*2^K = 2^3*2^K := by rfl
      _ = 2^(3+K) := by rw [Nat.pow_add]
      _ = 2^(K+3) := by congr 1; omega
  have h16 : 16*2^K = 2*(2^a*2^(m+2)) := by
    calc
      16*2^K = 2*(8*2^K) := by omega
      _ = 2*2^(K+3) := by rw [h8]
      _ = 2*(2^a*2^(m+2)) := by rw [hPowFactor]
  have hC : C+1 = 2^(m+2) := by
    dsimp [C]
    have hpos : 1 ≤ 2^(m+2) := Nat.one_le_pow (m+2) 2 (by decide)
    exact Nat.sub_add_cancel hpos
  have hP' : 2*P+2*(2^a)+q = 2*(2^a*2^(m+2))+2*K+5 := by
    calc
      2*P+2*(2^a)+q = 2*P+2^(K+2-m)+q := by rw [hShift]
      _ = 2*P+D := by rw [hD]; ac_rfl
      _ = 16*2^K+2*K+5 := hP
      _ = 2*(2^a*2^(m+2))+2*K+5 := by rw [h16]
  have hCmul : 2*(2^a*2^(m+2)) = 2*(2^a*C)+2*(2^a) := by
    rw [← hC, Nat.mul_add, Nat.mul_add]
    ac_rfl
  have hPcancel : 2*P+q = 2*(2^a*C)+2*K+5 := by
    rw [hCmul] at hP'
    omega
  have hEq : 2*P = 2*(2^a*C+E) := by
    rw [Nat.mul_add]
    omega
  have hPdecomp : P = 2^a*C+E := by omega
  have hEsmall : E < 2^a := by omega
  have hTBound := dyadic_factor_remainder_bound a t P E C d hEpos hEsmall hPdecomp hPval
  have hPowLt : 2^t < 2^a := by omega
  have hta : t < a := by
    by_cases hle : a ≤ t
    · have hpow : 2^a ≤ 2^t := Nat.pow_le_pow_right (by decide) hle
      omega
    · omega
  constructor
  · omega
  · dsimp [a] at hta
    omega

private theorem mul_left_cancel_of_pos (a b c : Nat)
    (ha : 0 < a) (h : a*b = a*c) : b = c := by
  induction b generalizing c with
  | zero =>
      cases c with
      | zero => rfl
      | succ c =>
          simp [Nat.mul_succ] at h
          omega
  | succ b ih =>
      cases c with
      | zero =>
          simp [Nat.mul_succ] at h
          omega
      | succ c =>
          have h' : a*b = a*c := by
            have hsum : a*b+a = a*c+a := by
              simpa [Nat.mul_succ] using h
            exact Nat.add_right_cancel hsum
          exact congrArg Nat.succ (ih c h')

/-- The exact even-parent entry-deficit identity implies the
post-m-even-reset deficit decomposition. -/
theorem even_parent_deficit_decomposition
    (K r m q D : Nat)
    (hm : m ≤ K)
    (hfactor : r+1 = 2^m*q)
    (hD0 : 4*2^K+1+r = 2^m*D) :
    D = 2^(K+2-m)+q := by
  have h4 : 4*2^K = 2^(K+2) := by
    calc
      4*2^K = 2^2*2^K := by rfl
      _ = 2^(2+K) := by rw [Nat.pow_add]
      _ = 2^(K+2) := by congr 1; omega
  have hpow : 2^(K+2) = 2^m*2^(K+2-m) := by
    calc
      2^(K+2) = 2^(m+(K+2-m)) := by congr 1; omega
      _ = 2^m*2^(K+2-m) := by rw [Nat.pow_add]
  have hmul : 2^m*D = 2^m*(2^(K+2-m)+q) := by
    calc
      2^m*D = 4*2^K+1+r := hD0.symm
      _ = 2^(K+2)+1+r := by rw [h4]
      _ = 2^(K+2)+2^m*q := by rw [← hfactor]; omega
      _ = 2^m*2^(K+2-m)+2^m*q := by rw [hpow]
      _ = 2^m*(2^(K+2-m)+q) := by rw [Nat.mul_add]
  have hpos1 : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
  have hpos : 0 < 2^m := by omega
  exact mul_left_cancel_of_pos (2^m) D (2^(K+2-m)+q) hpos hmul

/-- The complete arithmetic even-parent join: the parent residual
factorization and entry-deficit identity, followed by the odd-exit
source equation, force both a logarithmic t cutoff and t+m≤K. -/
theorem even_parent_odd_exit_exponent_bound_from_residual
    (K r m q D P t d : Nat)
    (hK : 7 ≤ K)
    (hrlo : K+2 ≤ r)
    (hrhi : r ≤ 2*K+3)
    (hfactorR : r+1 = 2^m*q)
    (hqOdd : q%2 = 1)
    (hD0 : 4*2^K+1+r = 2^m*D)
    (hP : 2*P+D = 16*2^K+2*K+5)
    (hPval : P = 2^t*d) :
    2^t ≤ K+2 ∧ t+m ≤ K := by
  have hBounds := even_parent_history_bounds K r m q hK hrlo hrhi hfactorR hqOdd
  rcases hBounds with ⟨hm, hmPow, hqBound⟩
  have hD := even_parent_deficit_decomposition K r m q D hm hfactorR hD0
  exact even_parent_odd_exit_exponent_bound K m q D P t d
    hK hm hmPow hqOdd hqBound hD hP hPval

private theorem odd_offset_add_parameter
    (h K : Nat)
    (hhigh : h+K+5 < 8*2^K)
    (hpar : (h+K)%2 = 1) :
    oddOffset h K + oddParameter h K = 8*2^K := by
  dsimp [oddOffset]
  apply Nat.sub_add_cancel
  dsimp [oddParameter]
  omega

/-- Source-connected form using the odd-reset parameter and deficit
definitions from LevelDeficitDynamics. The even-parent history facts
remain explicit hypotheses, while the odd-exit source equation is
derived from odd_deficit_identity. -/
theorem even_parent_actual_odd_exit_exponent_bound
    (K h r m q t d : Nat)
    (hK : 7 ≤ K)
    (hrlo : K+2 ≤ r)
    (hrhi : r ≤ 2*K+3)
    (hfactorR : r+1 = 2^m*q)
    (hqOdd : q%2 = 1)
    (hD0 : 4*2^K+1+r = 2^m*deficit h K)
    (hhigh : h+K+5 < 8*2^K)
    (hpar : (h+K)%2 = 1)
    (hfactor : oddParameter h K = 2^t*d) :
    2^t ≤ K+2 ∧ t+m ≤ K := by
  let P : Nat := oddParameter h K
  let D : Nat := deficit h K
  have hP : 2*P+D = 16*2^K+2*K+5 := by
    dsimp [P, D]
    clear hD0 hfactorR hqOdd hrlo hrhi hK hfactor
    have hd := odd_deficit_identity h K hhigh hpar
    have hOff := odd_offset_add_parameter h K hhigh hpar
    omega
  exact even_parent_odd_exit_exponent_bound_from_residual
    K r m q D P t d hK hrlo hrhi hfactorR hqOdd hD0 hP hfactor

#print axioms even_parent_history_bounds
#print axioms even_parent_odd_exit_exponent_bound
#print axioms even_parent_deficit_decomposition
#print axioms even_parent_odd_exit_exponent_bound_from_residual
#print axioms even_parent_actual_odd_exit_exponent_bound

end CascadeLevelDeficit
