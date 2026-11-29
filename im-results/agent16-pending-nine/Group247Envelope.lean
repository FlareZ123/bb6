import Lean

namespace BB6.Agent16.Group247Envelope

def tower : Nat → Nat
  | 0 => 2
  | h+1 => 2 ^ tower h

theorem self_le_two_pow (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos n
    omega

theorem tower_mono_step (h : Nat) : tower h ≤ tower (h+1) :=
  self_le_two_pow (tower h)

theorem tower_mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.le_trans (ih hab) (tower_mono_step b)
    · have ha : a = b+1 := by omega
      subst a
      exact Nat.le_refl _

theorem tower_ge_65536 {h : Nat} (hh : 3 ≤ h) : 65536 ≤ tower h := by
  have ht : tower 3 = 65536 := by decide
  rw [← ht]
  exact tower_mono hh

theorem eight_mul_le_pow {n : Nat} (hn : 16 ≤ n) : 8*n ≤ 2^n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk]
  clear hk hn n
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 16+k.succ = (16+k).succ by omega, Nat.pow_succ]
    have hpos : 8 ≤ 8*(16+k) := by omega
    omega

theorem square_term_bound {X J : Nat} (hX : 65536 ≤ X)
    (hJ : J ≤ 16262*(X+1)) : J ≤ X*X := by
  have h₁ : 16262*(X+1) ≤ 32768*X := by omega
  exact Nat.le_trans hJ (Nat.le_trans h₁ (Nat.mul_le_mul_right X (by omega)))

theorem product_bound {X J q K : Nat} (hX : 65536 ≤ X)
    (hJ : J ≤ 16262*(X+1)) (hq : q ≤ X)
    (hK : 3*K+2 = (3*J+11)*4^(q+1)) : K ≤ 2^(4*X+4) := by
  have hJ' := square_term_bound hX hJ
  have hXX : 11 ≤ X*X := by
    exact Nat.le_trans (by omega : 11 ≤ X) (Nat.le_mul_of_pos_left X (by omega))
  have ha : 3*J+11 ≤ 4*(X*X) := by omega
  have hb : 4^(q+1) ≤ 4^(X+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ := Nat.mul_le_mul ha hb
  have h₂ : K ≤ (3*J+11)*4^(q+1) := by omega
  have hpow : X*X ≤ 2^X * 2^X := Nat.mul_le_mul (self_le_two_pow X) (self_le_two_pow X)
  have h₃ : 4*(X*X)*4^(X+1) ≤ 4*(2^X*2^X)*4^(X+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
  have heq : 4*(2^X*2^X)*4^(X+1) = 2^(4*X+4) := by
    rw [show 4 = 2^2 by decide, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  exact Nat.le_trans h₂ (Nat.le_trans h₁ (Nat.le_trans h₃ (Nat.le_of_eq heq)))

theorem cap_transition {X J q K n : Nat} (hX : 65536 ≤ X)
    (hJ : J ≤ 16262*(X+1)) (hq : q ≤ X) (hn : n ≤ X)
    (hK : 3*K+2 = (3*J+11)*4^(q+1)) :
    n+(K+1) ≤ 2^(2^X) := by
  have hK' := product_bound hX hJ hq hK
  have h₁ : X+1 ≤ 2^(4*X+4) :=
    Nat.le_trans (self_le_two_pow (X+1)) (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : n+(K+1) ≤ 2^(4*X+5) := by
    rw [show 4*X+5 = (4*X+4).succ by omega, Nat.pow_succ]
    omega
  exact Nat.le_trans h₂ (Nat.pow_le_pow_right (by decide) (by
    have := eight_mul_le_pow (by omega : 16 ≤ X)
    omega))

theorem cap_shift {X v a b : Nat} (hX : 65536 ≤ X) (hv : v ≤ X) (ha : a ≤ 3) :
    v+a-b ≤ 2^(2^X) := by
  have h₁ : v+a-b ≤ X+3 := by omega
  have h₂ : X+3 ≤ 2^X := by
    have := eight_mul_le_pow (by omega : 16 ≤ X)
    omega
  exact Nat.le_trans h₁ (Nat.le_trans h₂ (self_le_two_pow (2^X)))

theorem tower_transition {h J q K n : Nat} (hh : 3 ≤ h)
    (hJ : J ≤ 16262*(tower h+1)) (hq : q ≤ tower h) (hn : n ≤ tower h)
    (hK : 3*K+2 = (3*J+11)*4^(q+1)) :
    n+(K+1) ≤ tower (h+2) :=
  cap_transition (tower_ge_65536 hh) hJ hq hn hK

theorem tower_shift {h v a b : Nat} (hh : 3 ≤ h) (hv : v ≤ tower h) (ha : a ≤ 3) :
    v+a-b ≤ tower (h+2) := cap_shift (tower_ge_65536 hh) hv ha

theorem primitive_cap {X n : Nat} (hX : 65536 ≤ X) (hn : n ≤ X) :
    32 + 32*n*(n+7) + 6 < 2^(2^X) := by
  have h₁ : 32*n*(n+7) ≤ 32*X*(X+7) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 32 hn) (by omega)
  have h₂ : X+7 ≤ 2*X := by omega
  have h₃ : 32*X*(X+7) ≤ 32*X*(2*X) := Nat.mul_le_mul_left _ h₂
  have h₄ : 32*X*(2*X) = 64*(X*X) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hp : X*X ≤ 2^X*2^X := Nat.mul_le_mul (self_le_two_pow X) (self_le_two_pow X)
  have h₅ : 64*(X*X) ≤ 2^(2*X+6) := by
    have hm := Nat.mul_le_mul_left 64 hp
    rw [show 64 = 2^6 by decide, ← Nat.pow_add, ← Nat.pow_add] at hm
    exact Nat.le_trans hm (Nat.pow_le_pow_right (by decide) (by omega))
  have h₆ : 38 < 2^(2*X+6) :=
    Nat.lt_of_lt_of_le (by decide : 38 < 2^6) (Nat.pow_le_pow_right (by decide) (by omega))
  have h₇ : 32+32*n*(n+7)+6 < 2^(2*X+7) := by
    rw [show 2*X+7 = (2*X+6).succ by omega,Nat.pow_succ]
    omega
  exact Nat.lt_of_lt_of_le h₇ (Nat.pow_le_pow_right (by decide) (by
    have := eight_mul_le_pow (by omega : 16 ≤ X)
    omega))

theorem primitive_tower {h n : Nat} (hh : 3 ≤ h) (hn : n ≤ tower h) :
    32+32*n*(n+7)+6 < tower (h+2) := primitive_cap (tower_ge_65536 hh) hn

#print axioms tower_transition
#print axioms tower_shift
#print axioms primitive_tower
end BB6.Agent16.Group247Envelope
