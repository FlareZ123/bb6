import H215ResidualTwo
import H215Transport
namespace H215

/-- The odd residual corridor consumes no unknown left-tail symbol. -/
theorem residual_odd_bridge (l w : Tape) :
    run 39 (B1 (P 1 (ZZ l)) (V 2 (cons false (Z 1 w)))) =
    some (C0 (Ones 3 l) (Z 3 w)) := rfl

/-- Odd alternating block: fold an arbitrary unary prefix into the C0 triple counter, retaining the untouched left tail. -/
theorem residual_odd_phase (d q p e s : Nat) (h : d+3+p=3*e+s) (l : Tape) :
    run (d*(6*d+33)+39+9*e)
      (B1 (P (2*d+1) (ZZ (Ones p l))) (V 2 (cons false (Z (q+1) blank)))) =
    some (C0 (Ones s l) (Z (e+d+q+3) blank)) := by
  have h₁ := defect_general_iter 1 2 d (Ones p l) (Z (q+1) blank)
  rw [show 1+2*d=2*d+1 by omega,show 6*(1+2)+6*d+15=6*d+33 by omega] at h₁
  have hR : Z d (Z (q+1) blank) = Z 1 (Z (d+q) blank) := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hR] at h₁
  have h₂ := residual_odd_bridge (Ones d (Ones p l)) (Z (d+q) blank)
  have hL : Ones 3 (Ones d (Ones p l)) = J e (Ones s l) := by
    rw [j_ones]
    simp only [Ones,rep_add]
    congr 1
    omega
  rw [hL] at h₂
  have h₃ := c0_drain_iter 0 e (Ones s l) (Z 3 (Z (d+q) blank))
  simp only [Nat.mul_zero,Nat.zero_add] at h₃
  change run (9*e) (C0 (J e (Ones s l)) (Z 3 (Z (d+q) blank))) =
    some (C0 (Ones s l) (Z e (Z 3 (Z (d+q) blank)))) at h₃
  have hR₂ : Z e (Z 3 (Z (d+q) blank)) = Z (e+d+q+3) blank := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hR₂] at h₃
  exact chain (chain h₁ h₂) h₃

theorem residual_odd_terminal (d q p e s a r : Nat) (hs : s≤2)
    (h : d+3+p=3*e+s) (ht : e+d+q+3=c0Eat s+2*a+r) :
    run (22+(12*d+27)*q+d*(6*d+33)+39+9*e+c0Cost s+14*a)
      (A0 (pre [true,true] (P (2*d+1) (J q (ZZ (Ones p blank))))) (cons true (Z 1 blank))) =
    some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s)))
      (cons true (Z r blank))) := by
  have h₁ := residual_drain (2*d+1) q (ZZ (Ones p blank))
  rw [show 6*(2*d+1+2)+9=12*d+27 by omega] at h₁
  have h₂ := residual_odd_phase d q p e s h blank
  rw [ht] at h₂
  have h₃ := c0_exit s a r hs
  have h₄ := chain (chain h₁ h₂) h₃
  rw [show 22+(12*d+27)*q+(d*(6*d+33)+39+9*e)+(c0Cost s+14*a) =
    22+(12*d+27)*q+d*(6*d+33)+39+9*e+c0Cost s+14*a by omega] at h₄
  exact h₄

theorem residual_odd_mass (d q p e s a r : Nat) (hs : s≤2)
    (h : d+3+p=3*e+s) (ht : e+d+q+3=c0Eat s+2*a+r) :
    2*(c0Base s+3*a)+(if s=2 then 11 else 3)+3*r =
    2*(2*d+1)+3*q+2+p+3+(if s=0 then 7 else if s=1 then 6 else 8) := by
  have hh : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hh with rfl|rfl|rfl <;> simp [c0Eat,c0Base] at * <;> omega

theorem lift_residual_odd_terminal {c : BB6Coverage.Config} (d q p e s a r : Nat) (hs : s≤2)
    (h : d+3+p=3*e+s) (ht : e+d+q+3=c0Eat s+2*a+r)
    (hc : relative c = A0 (pre [true,true] (P (2*d+1) (J q (ZZ (Ones p blank))))) (cons true (Z 1 blank))) :
    ∃ c', BB6Coverage.run table (22+(12*d+27)*q+d*(6*d+33)+39+9*e+c0Cost s+14*a) c = some c' ∧
      relative c' = A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s))) (cons true (Z r blank)) := by
  apply lift_run
  rw [hc]
  exact residual_odd_terminal d q p e s a r hs h ht

#print axioms residual_odd_bridge
#print axioms residual_odd_phase
#print axioms residual_odd_terminal
#print axioms residual_odd_mass
#print axioms lift_residual_odd_terminal
end H215
