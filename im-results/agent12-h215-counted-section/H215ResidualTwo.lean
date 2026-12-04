import H215Residual
namespace H215

theorem residual_even_from_B (d q a r : Nat) (hd : 3≤d) (h : d+q=2*a+r)
    (l : Tape) :
    run (d*(6*d+27)+38+14*a)
      (B1 (P (2*d) (ZZ l)) (V 2 (cons false (Z q blank)))) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (d-2) l)))
      (cons true (Z r blank))) := by
  have h₂ := defect_general_iter 0 2 d l (Z q blank)
  simp only [Nat.zero_add] at h₂
  have hp0 (v : Tape) : P 0 v = v := rfl
  rw [hp0] at h₂
  have hc₂ : 6*2+6*d+15=6*d+27 := by omega
  rw [hc₂] at h₂
  have hz : Z d (Z q blank) = Z 2 (Z (d+q-2) blank) := by
    simp only [Z,rep_add]
    congr 1
    omega
  rw [hz] at h₂
  have hL : Ones d l = J 1 (Ones (d-3) l) := by
    rw [j_ones]
    change Ones d l = Ones 3 (Ones (d-3) l)
    simp only [Ones,rep_add]; congr 1; omega
  rw [hL] at h₂
  have h₃ := residual_finish (Ones (d-3) l) (Z (d+q-2) blank)
  have hL₂ : cons true (Ones (d-3) l) = Ones (d-2) l := by
    change Ones 1 (Ones (d-3) l) = Ones (d-2) l
    simp only [Ones,rep_add]; congr 1; omega
  have hR : Z 2 (Z (d+q-2) blank) = Z (2*a) (Z r blank) := by
    simp only [Z,rep_add]; congr 1; omega
  have h₃' : run 38 (B1 (ZZ (J 1 (Ones (d-3) l))) (V 2 (cons false (Z 2 (Z (d+q-2) blank))))) =
    some (A0 (pre [true,true] (P 3 (Ones (d-2) l))) (S a (cons true (Z r blank)))) := by
    rw [← z_align,← hR,← hL₂]
    exact h₃
  have h₄ := a_sweep 3 a (Ones (d-2) l) (cons true (Z r blank))
  rw [show 3+3*a=3*a+3 by omega] at h₄
  exact chain (chain h₂ h₃') h₄

theorem residual_two_return (d q a r : Nat) (hd : 3≤d) (h : d+q+2=2*a+r)
    (l : Tape) :
    run (22+(12*d+27)*(q+1)+d*(6*d+27)+38+14*a)
      (A0 (pre [true,true] (P (2*d+1) (J q (pre [true,true,false] l)))) (cons true (Z 1 blank))) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (d-2) l)))
      (cons true (Z r blank))) := by
  have h₁ := residual_drain (2*d+1) q (pre [true,true,false] l)
  have hc : 6*(2*d+1+2)+9=12*d+27 := by omega
  rw [hc] at h₁
  have h₂ := two_general (2*d) 2 l (Z (q+1) blank)
  have hc₂ : 6*(2*d+2+1)+9=12*d+27 := by omega
  rw [hc₂] at h₂
  have hz : Z 1 (Z (q+1) blank) = Z (q+2) blank := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hz] at h₂
  have h₃ := residual_even_from_B d (q+2) a r hd (by omega) l
  have h₄ := chain (chain h₁ h₂) h₃
  have ht : 22+(12*d+27)*q+(12*d+27)+(d*(6*d+27)+38+14*a) =
    22+(12*d+27)*(q+1)+d*(6*d+27)+38+14*a := by
    simp only [Nat.mul_add,Nat.mul_one]; omega
  rw [ht] at h₄
  exact h₄

theorem residual_two_mass (d q a r : Nat) (hd : 3≤d) (h : d+q+2=2*a+r) :
    2*(3*a+3)+(d-2)+3*r = 2*(2*d+1)+3*q+3+3+2 := by omega

#print axioms residual_two_return
#print axioms residual_two_mass
end H215
