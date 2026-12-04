import H215ExitMore
namespace H215

/-- All even alternating blocks, both parity combinations of the accumulated
    triples. The output retains the exact right suffix. -/
theorem even_defect_general (d q a r : Nat) (h : d+q = 2*a+r)
    (hd : 3 ≤ d) (l : Tape) :
    run (d*(6*d+15)+21+14*a)
      (B1 (P (2*d) (ZZ l)) (K (Z q blank))) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (d-3) l)))
      (cons true (Z r blank))) := by
  have h₁ := defect_drain_iter 0 d l (Z q blank)
  simp only [Nat.mul_zero,Nat.zero_add] at h₁
  have hp0 (v : Tape) : P 0 v = v := rfl
  rw [hp0] at h₁
  have hL : Ones d l = J 1 (Ones (d-3) l) := by
    rw [j_ones]
    change Ones d l = Ones 3 (Ones (d-3) l)
    simp only [Ones,rep_add]
    congr 1
    omega
  have hR : Z d (Z q blank) = Z (2*a) (Z r blank) := by
    rw [Z,rep_add,rep_add,h]
  rw [hL,hR] at h₁
  have h₂ := even_finish (Ones (d-3) l) (Z (2*a) (Z r blank))
  rw [z_align] at h₂
  have h₃ := a_sweep 3 a (Ones (d-3) l) (cons true (Z r blank))
  rw [show 3+3*a = 3*a+3 by omega] at h₃
  exact chain (chain h₁ h₂) h₃

theorem unary_residue_zero_general (d q a r : Nat) (h : d+q=2*a+r)
    (hd : 3≤d) (l : Tape) :
    run (10+(12*d+9)*q+d*(6*d+15)+21+14*a)
      (A0 (pre [true,true] (P (2*d) (J q (ZZ l)))) (cons true blank)) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (d-3) l)))
      (cons true (Z r blank))) := by
  have h₁ := chain (entry (P (2*d) (J q (ZZ l)))) (drain_iter (2*d) q (ZZ l) blank)
  have h₂ := even_defect_general d q a r h hd l
  have ht : 6*(2*d)+9 = 12*d+9 := by omega
  rw [ht] at h₁
  have h₃ := chain h₁ h₂
  rw [show 10+(12*d+9)*q+(d*(6*d+15)+21+14*a) =
    10+(12*d+9)*q+d*(6*d+15)+21+14*a by omega] at h₃
  exact h₃

theorem unary_residue_two_general (d q a r : Nat) (h : d+q+1=2*a+r)
    (hd : 3≤d) (l : Tape) :
    run (10+(12*d+15)*(q+1)+d*(6*d+15)+21+14*a)
      (A0 (pre [true,true] (P (2*d+1) (J q (pre [true,true,false] l)))) (cons true blank)) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (d-3) l)))
      (cons true (Z r blank))) := by
  have h₁ := chain (entry (P (2*d+1) (J q (pre [true,true,false] l)))) (drain_iter (2*d+1) q (pre [true,true,false] l) blank)
  have h₂ := two_general (2*d) 0 l (Z 1 (Z q blank))
  simp only [Nat.add_zero] at h₂
  change run (6*(2*d+1)+9) (B1 (P (2*d+1) (pre [true,true,false] l)) (K (Z q blank))) =
    some (B1 (P (2*d) (ZZ l)) (K (Z 1 (Z q blank)))) at h₂
  have hR : Z 1 (Z q blank) = Z (q+1) blank := by
    rw [Z,rep_add,Nat.add_comm]
  rw [hR] at h₂
  have h₃ := even_defect_general d (q+1) a r (by omega) hd l
  have h₄ := chain (chain h₁ h₂) h₃
  have ht : 10+(6*(2*d+1)+9)*q+(6*(2*d+1)+9)+(d*(6*d+15)+21+14*a) =
    10+(12*d+15)*(q+1)+d*(6*d+15)+21+14*a := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [ht] at h₄
  exact h₄

#print axioms even_defect_general
#print axioms unary_residue_zero_general
#print axioms unary_residue_two_general

theorem odd_defect_general (d q e s : Nat) (h : d+2 = 3*e+s) (l : Tape) :
    run (d*(6*d+21)+16+9*e)
      (B1 (P (2*d+1) (ZZ l)) (K (Z q blank))) =
    some (C0 (Ones s l) (Z (e+d+q+2) blank)) := by
  have h₁ := defect_drain_iter 1 d l (Z q blank)
  rw [show 1+2*d = 2*d+1 by omega,show 6*1+6*d+15=6*d+21 by omega] at h₁
  have h₂ : run 16 (B1 (P 1 (ZZ (Ones d l))) (K (Z d (Z q blank)))) =
    some (C0 (pre [true,true] (Ones d l)) (Z 2 (Z d (Z q blank)))) := rfl
  have hL : pre [true,true] (Ones d l) = J e (Ones s l) := by
    change Ones 2 (Ones d l) = J e (Ones s l)
    rw [j_ones]
    simp only [Ones,rep_add]
    congr 1
    omega
  rw [hL] at h₂
  have h₃ := c0_drain_iter 0 e (Ones s l) (Z 2 (Z d (Z q blank)))
  simp only [Nat.mul_zero,Nat.zero_add] at h₃
  change run (9*e) (C0 (J e (Ones s l)) (Z 2 (Z d (Z q blank)))) =
    some (C0 (Ones s l) (Z e (Z 2 (Z d (Z q blank))))) at h₃
  have hr : Z e (Z 2 (Z d (Z q blank))) = Z (e+d+q+2) blank := by
    simp only [Z,rep_add]
    congr 1
    omega
  rw [hr] at h₃
  exact chain (chain h₁ h₂) h₃

theorem unary_odd_residue_zero_general (d q e s : Nat) (h : d+2=3*e+s)
    (l : Tape) :
    run (10+(12*d+15)*q+d*(6*d+21)+16+9*e)
      (A0 (pre [true,true] (P (2*d+1) (J q (ZZ l)))) (cons true blank)) =
    some (C0 (Ones s l) (Z (e+d+q+2) blank)) := by
  have h₁ := chain (entry (P (2*d+1) (J q (ZZ l)))) (drain_iter (2*d+1) q (ZZ l) blank)
  have h₂ := odd_defect_general d q e s h l
  have h₃ := chain h₁ h₂
  have ht : 10+(6*(2*d+1)+9)*q+(d*(6*d+21)+16+9*e) =
    10+(12*d+15)*q+d*(6*d+21)+16+9*e := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [ht] at h₃
  exact h₃

#print axioms odd_defect_general
#print axioms unary_odd_residue_zero_general

/-- Nominal finite-word lengths, including the explicit right residual
    triples, increase by one across both unary input families. A common
    untouched left suffix contributes equally to both sides. -/
theorem residue_zero_mass (d q a r : Nat) (h : d+q=2*a+r) (hd : 3≤d) :
    2*(3*a+3)+(d-3)+3*r = 2*(2*d)+3*q+2+1 := by omega

theorem residue_two_mass (d q a r : Nat) (h : d+q+1=2*a+r) (hd : 3≤d) :
    2*(3*a+3)+(d-3)+3*r = 2*(2*d+1)+3*q+3+1 := by omega

#print axioms residue_zero_mass
#print axioms residue_two_mass
end H215
