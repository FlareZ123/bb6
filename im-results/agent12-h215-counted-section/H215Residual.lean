import H215Terminal
namespace H215

/-- Recycle a single residual triple on the right, with arbitrary left
    suffix. The next corridor has two alternating pairs. -/
theorem residual_entry (l : Tape) :
    run 22 (A0 (pre [true,true] l) (cons true (Z 1 blank))) =
    some (B1 l (V 2 (cons false (Z 1 blank)))) := by
  have he : cons true (Z 1 blank) = pre [true,true,false,true] blank := rfl
  rw [he]
  have h₁ := exit_one l
  have hb : V 2 blank = V 2 (cons false blank) := by
    have hh : cons false blank = blank := by funext x; cases x <;> rfl
    rw [hh]
  rw [hb] at h₁
  exact chain h₁ (b_drain_general 0 2 l blank)

theorem residual_drain (k q : Nat) (l : Tape) :
    run (22+(6*(k+2)+9)*q)
      (A0 (pre [true,true] (P k (J q l))) (cons true (Z 1 blank))) =
    some (B1 (P k l) (V 2 (cons false (Z (q+1) blank)))) := by
  have h₁ := residual_entry (P k (J q l))
  have h₂ := b_drain_general_iter k 2 q l (Z 1 blank)
  have he : Z q (Z 1 blank) = Z (q+1) blank := rep_add _ _ _ _
  rw [he] at h₂
  exact chain h₁ h₂

theorem residual_finish (l w : Tape) :
    run 38 (B1 (ZZ (J 1 l)) (V 2 (cons false (Z 2 w)))) =
    some (A0 (pre [true,true] (P 3 (cons true l))) (cons true (Z 2 w))) := rfl

theorem odd_nominal_mass (d q p e s a r : Nat) (hs : s≤2)
    (h : d+2+p=3*e+s) (ht : e+d+q+2=c0Eat s+2*a+r) :
    2*(c0Base s+3*a)+(if s=2 then 11 else 3)+3*r =
    2*(2*d+1)+3*q+2+p+(if s=0 then 6 else if s=1 then 5 else 7) := by
  have hh : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hh with rfl|rfl|rfl <;> simp [c0Eat,c0Base] at * <;> omega

#print axioms residual_entry
#print axioms residual_drain
#print axioms residual_finish
#print axioms odd_nominal_mass

theorem residual_even_return (d q a r : Nat) (hd : 3≤d) (h : d+q+1=2*a+r)
    (l : Tape) :
    run (22+(12*d+21)*q+d*(6*d+27)+38+14*a)
      (A0 (pre [true,true] (P (2*d) (J q (ZZ l)))) (cons true (Z 1 blank))) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (d-2) l)))
      (cons true (Z r blank))) := by
  have h₁ := residual_drain (2*d) q (ZZ l)
  have hc : 6*(2*d+2)+9=12*d+21 := by omega
  rw [hc] at h₁
  have h₂ := defect_general_iter 0 2 d l (Z (q+1) blank)
  simp only [Nat.zero_add] at h₂
  have hp0 (v : Tape) : P 0 v = v := rfl
  rw [hp0] at h₂
  have hc₂ : 6*2+6*d+15=6*d+27 := by omega
  rw [hc₂] at h₂
  have hz : Z d (Z (q+1) blank) = Z 2 (Z (d+q-1) blank) := by
    simp only [Z,rep_add]
    congr 1
    omega
  rw [hz] at h₂
  have hL : Ones d l = J 1 (Ones (d-3) l) := by
    rw [j_ones]
    change Ones d l = Ones 3 (Ones (d-3) l)
    simp only [Ones,rep_add]; congr 1; omega
  rw [hL] at h₂
  have h₃ := residual_finish (Ones (d-3) l) (Z (d+q-1) blank)
  have hL₂ : cons true (Ones (d-3) l) = Ones (d-2) l := by
    change Ones 1 (Ones (d-3) l) = Ones (d-2) l
    simp only [Ones,rep_add]; congr 1; omega
  have hR : Z 2 (Z (d+q-1) blank) = Z (2*a) (Z r blank) := by
    simp only [Z,rep_add]; congr 1; omega
  -- Rewrite only the output of the fixed transition, not its input.
  have h₃' : run 38 (B1 (ZZ (J 1 (Ones (d-3) l))) (V 2 (cons false (Z 2 (Z (d+q-1) blank))))) =
    some (A0 (pre [true,true] (P 3 (Ones (d-2) l))) (S a (cons true (Z r blank)))) := by
    rw [← z_align,← hR,← hL₂]
    exact h₃
  have h₄ := a_sweep 3 a (Ones (d-2) l) (cons true (Z r blank))
  rw [show 3+3*a=3*a+3 by omega] at h₄
  exact chain (chain (chain h₁ h₂) h₃') h₄

theorem residual_even_mass (d q a r : Nat) (hd : 3≤d) (h : d+q+1=2*a+r) :
    2*(3*a+3)+(d-2)+3*r = 2*(2*d)+3*q+2+3+2 := by omega

#print axioms residual_even_return
#print axioms residual_even_mass
end H215
