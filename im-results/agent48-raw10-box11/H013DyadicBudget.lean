import Std

namespace H013Separator

/-- Least latent reserve which survives every ordinary A epoch until
a positive local capacity first becomes saturated. -/
def dyadicFloor (q : Nat) : Nat := 2^q.log2

theorem dyadicFloor_bounds (q : Nat) (hq : 0<q) :
    dyadicFloor q≤q ∧ q<2*dyadicFloor q := by
  have H := (Nat.log2_eq_iff (show q≠0 by omega)).1 (rfl : q.log2=q.log2)
  simp only [Nat.pow_succ, Nat.mul_comm] at H
  exact H

theorem dyadicFloor_halve (q : Nat) (hq : 1<q) :
    dyadicFloor q = 2*dyadicFloor (q/2) := by
  have H := dyadicFloor_bounds (q/2) (by omega)
  have he : q.log2=(q/2).log2+1 := by
    apply (Nat.log2_eq_iff (show q≠0 by omega)).2
    simp only [Nat.pow_succ]
    unfold dyadicFloor at H
    constructor <;> omega
  unfold dyadicFloor
  rw [he,Nat.pow_succ,Nat.mul_comm]

theorem dyadicFloor_one : dyadicFloor 1=1 := by decide

/-- Exact, not merely sufficient, arithmetic criterion: the first
local saturation occurs after log2(q) ordinary A epochs, and the latent
budget remains nonzero there exactly under the stated inequality. -/
theorem dyadic_saturation_iff (q B : Nat) (hq : 0<q) :
    (q/2^q.log2=1 ∧ 0<B/2^q.log2) ↔ dyadicFloor q≤B := by
  have h := dyadicFloor_bounds q hq
  unfold dyadicFloor at *
  have hp := Nat.two_pow_pos q.log2
  have hq' : q/2^q.log2=1 := (Nat.div_eq_iff hp).2 (by omega)
  constructor
  · intro H
    simpa using (Nat.le_div_iff_mul_le hp).1 (show 1≤B/2^q.log2 by omega)
  · intro hB
    exact ⟨hq',by have H := (Nat.le_div_iff_mul_le hp).2 (show 1*2^q.log2≤B by simpa using hB); omega⟩

theorem dyadic_halving_iff (q B : Nat) (hq : 1<q) :
    dyadicFloor (q/2)≤B/2 ↔ dyadicFloor q≤B := by
  rw [dyadicFloor_halve q hq,Nat.le_div_iff_mul_le (by decide : 0<2)]
  omega

/-- Closing an F frontier prepends a doubler *without* consuming an
ordinary service. Its local capacity rounds up, its latent reserve
down. This is the exact threshold for the entire next dormant epoch. -/
def closeThreshold (q : Nat) : Nat := 2*dyadicFloor ((q+1)/2)

theorem close_threshold_iff (q B : Nat) :
    dyadicFloor ((q+1)/2)≤B/2 ↔ closeThreshold q≤B := by
  rw [Nat.le_div_iff_mul_le (by decide : 0<2)]
  unfold closeThreshold
  omega

/-- The extra threshold is only triggered at the top of a dyadic bin:
q = 2^(k+1)-1, including q=1. Everywhere else it equals dyadicFloor q. -/
theorem close_threshold_exact (q : Nat) (hq : 0<q) :
    closeThreshold q =
      if q+1=2*dyadicFloor q then 2*dyadicFloor q else dyadicFloor q := by
  have H := dyadicFloor_bounds q hq
  by_cases h : q+1=2*dyadicFloor q
  · have hh : (q+1)/2=dyadicFloor q := by omega
    have hp : dyadicFloor (dyadicFloor q)=dyadicFloor q := by
      unfold dyadicFloor
      have he : (2^q.log2).log2=q.log2 := by
        apply (Nat.log2_eq_iff (by have H := Nat.two_pow_pos q.log2; omega)).2
        rw [Nat.pow_succ]
        have H := Nat.two_pow_pos q.log2
        omega
      rw [he]
    simp only [closeThreshold,if_pos h,hh,hp]
  · have hq2 : 1<q := by
      by_cases hn : q=1
      · simp [hn,dyadicFloor_one] at h
      · omega
    have h1 := dyadicFloor_halve q hq2
    have h2 := dyadicFloor_bounds (q/2) (by omega)
    have h3 : ((q+1)/2).log2=(q/2).log2 := by
      apply (Nat.log2_eq_iff (by omega)).2
      unfold dyadicFloor at *
      rw [Nat.pow_succ]
      constructor <;> omega
    rw [if_neg h]
    unfold closeThreshold dyadicFloor
    rw [h3]
    simpa [dyadicFloor] using h1.symm

/-- Example where strict old domination fails but all scheduled
ordinary halvings still retain positive resource at saturation. -/
theorem dyadic_strict_gain :
    dyadicFloor 7≤4 ∧ ¬ 7≤4 ∧ closeThreshold 5≤4 ∧ ¬ 2*((5+1)/2)≤4 := by decide

#print axioms dyadic_saturation_iff
#print axioms dyadic_halving_iff
#print axioms close_threshold_exact
#print axioms dyadic_strict_gain
end H013Separator
