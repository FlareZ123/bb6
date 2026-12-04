import Std

/-! Arithmetic consequences of the H023 admissible frontier recurrence.
The source identities that instantiate these hypotheses are described in
SparseB.md. No assertion about an infinite authentic orbit is made. -/

namespace H023.SparseB

structure Birth where
  d : Nat
  J : Nat
  W : Nat
  F : Nat
  eligible : d % 4 = 3
  jmod : J % 4 = 0
  wpos : 1 ≤ W
  j_eq : J = d + W
  f_eq : F = d + J + 2

theorem birth_frontier_mod (b : Birth) : b.F % 4 = 1 := by
  have := b.eligible
  have := b.jmod
  have := b.f_eq
  omega

theorem next_birth_gap (a b : Birth) (h : a.F < b.d) :
    2 * a.d + 5 ≤ b.d := by
  have ha := a.eligible
  have hj := a.j_eq
  have hf := a.f_eq
  have hw := a.wpos
  have hb := b.eligible
  omega

/-- A finite interval of a sequence of born B labels has exponential
spacing, including the additive parity correction. -/
theorem shifted_growth (d : Nat → Nat) (i n : Nat)
    (step : ∀ k, i ≤ k → k < i+n → 2*d k+5 ≤ d (k+1)) :
    2^n * (d i + 5) ≤ d (i+n) + 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun k hk hkn => step k hk (by omega))
    have h₂ := step (i+n) (by omega) (by omega)
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (d i+5), ← Nat.mul_assoc]
    have h₃ := Nat.mul_le_mul_right 2 h₁
    rw [show i+(n+1)=i+n+1 by omega]
    omega

/-- Any interval [lo, hi] containing n+1 consecutively born labels
satisfies this bound; intermediate positions need not be enumerated. -/
theorem interval_bound (d : Nat → Nat) (i n lo hi : Nat)
    (step : ∀ k, i ≤ k → k < i+n → 2*d k+5 ≤ d (k+1))
    (hl : lo ≤ d i) (hu : d (i+n) ≤ hi) :
    2^n * (lo+5) ≤ hi+5 := by
  have h := shifted_growth d i n step
  have hh : lo+5 ≤ d i+5 := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left (2^n) hh) (by omega)

theorem prefix_bound (d : Nat → Nat) (n hi : Nat)
    (step : ∀ k, 0 ≤ k → k < n → 2*d k+5 ≤ d (k+1))
    (hfirst : 3 ≤ d 0) (hlast : d n ≤ hi) :
    2^(n+3) ≤ hi+5 := by
  have h := interval_bound d 0 n 3 hi (by simpa using step) hfirst (by simpa using hlast)
  rw [Nat.pow_add]
  exact h

theorem at_most_one_in_double_interval (a b : Birth) (h : a.F < b.d)
    (lo hi : Nat) (hl : lo ≤ a.d) (hu : b.d ≤ hi)
    (hrange : hi < 2*lo+5) : False := by
  have := next_birth_gap a b h
  omega

/-- Counter mass and terminal scale after an arbitrary number of full
resets, instantiated at an odd-unary exit. -/
theorem odd_exit_growth (j p r A L J' : Nat)
    (hm : A = j+p+r+1) (hs : L = p+3*r+2)
    (hj : j ≤ 2*r) (hout : J' = A+L+2) :
    2*A+3 ≤ J' := by omega

theorem equal_exit_growth (j p r A L J' : Nat)
    (hm : A = j+p+r+1) (hs : L = p+3*r+2)
    (hj : j = 2*r) (hout : J' = 4*L+2) :
    2*A+3 ≤ J' := by omega

theorem receiving_mass (A M W : Nat)
    (h : 2*A+11 = 2*M+W) (hw : 11 ≤ W) : M ≤ A := by omega

theorem odd_return_doubles (J A J' : Nat)
    (hA : J+4 ≤ A) (ho : 2*A+3 ≤ J') :
    2*J+11 ≤ J' := by omega

/-- Given two B-producing transitions in a fixed scale, an intervening
third one would require a third starting counter outside the scale.
The constants match the exact distinguished-reset interval. -/
theorem three_starts_impossible (P s J₁ J₂ J₃ : Nat)
    (hp : 3*s ≤ P+20)
    (hlo : P ≤ J₁+s+3)
    (hhi : J₃+s+5 ≤ 3*P)
    (h12 : 2*J₁+11 ≤ J₂) (h23 : 2*J₂+11 ≤ J₃) :
    False := by omega

theorem ternary_linear_bound (s : Nat) : 3*s ≤ 3^(s+1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s+1+1 = (s+1)+1 by rfl, Nat.pow_succ]
    have hpos : 0 < 3^(s+1) := Nat.pow_pos (by decide)
    omega

theorem two_per_level (s J₁ J₂ J₃ : Nat)
    (hlo : 3^(s+1) ≤ J₁+s+3)
    (hhi : J₃+s+5 ≤ 3^(s+2))
    (h12 : 2*J₁+11 ≤ J₂) (h23 : 2*J₂+11 ≤ J₃) :
    False := by
  apply three_starts_impossible (3^(s+1)) s J₁ J₂ J₃
    (by have := ternary_linear_bound s; omega) hlo
  · rw [show s+2=(s+1)+1 by omega, Nat.pow_succ] at hhi
    simpa [Nat.mul_comm] using hhi
  · exact h12
  · exact h23

/-- A completed O block's C-contact is strictly below its completed
distinguished index, as is its Eexpand contact. A B birth is below it
when the right frontier is positive. -/
theorem historical_C_below (d Jb J W m : Nat)
    (h : Jb = W+d+m+3) (old : Jb ≤ J) : d < J := by omega

theorem historical_E_below (d Jb J W : Nat)
    (h : Jb = W+d+2) (old : Jb ≤ J) : d < J := by omega

theorem historical_B_below (d Jb J W : Nat)
    (h : Jb = W+d) (old : Jb ≤ J) (hw : 0 < W) : d < J := by omega

/-- In the upper half of a scale an O exit, including one after arbitrary
nested gates, necessarily leaves that scale. Here M is the mass of the
last large gate, A the final counter mass (after all resets). -/
theorem upper_half_O_crosses (J s N d M A J' : Nat)
    (hd : J+s+10+d=N) (hh : d < J)
    (hm : J+s+10 ≤ M) (ha : M ≤ A)
    (hout : 2*A+3 ≤ J') : N < J' := by omega

/-- In particular, the first direct gate that consults a completed
C, Eexpand or B contact is already in the upper half. -/
theorem low_half_excludes_old_O_labels (J s N d Jb W t : Nat)
    (hd : J+s+10+d=N) (hlow : 2*J+s+10 ≤ N)
    (hcompleted : Jb ≤ J) (hlabel : Jb = W+d+t)
    (hpos : 0 < W+t) : False := by omega

#print axioms next_birth_gap
#print axioms interval_bound
#print axioms prefix_bound
#print axioms two_per_level
#print axioms upper_half_O_crosses
#print axioms low_half_excludes_old_O_labels
end H023.SparseB
