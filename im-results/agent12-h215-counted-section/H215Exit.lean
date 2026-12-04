import H215Nested
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem exit_seed8 (l w : Tape) :
  run 8 (A0 (pre [true,true] l) (K (Z 2 w))) =
    some (A0 (pre [true,true] (ZZ (Ones 4 l))) (pre [true,true,false,true] w)) := rfl

theorem exit_align (n : Nat) (w : Tape) :
  pre [true,true,false,true] (Z (2*n) w) =
    S n (pre [true,true,false,true] w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Z 2 (Z (2*n) w) = Z (2*(n+1)) w := by
      rw [show 2*(n+1) = 2+2*n by omega]
      exact rep_add _ _ _ _
    rw [← h]
    change pre [true,true,false,true,true,false] (pre [true,true,false,true] (Z (2*n) w)) = _
    rw [ih]
    rfl

theorem exit_six (l r : Tape) :
  run 6 (B1 (pre [false,false,true] l) (V 1 r)) =
    some (C1 (cons false (pre [true,true] l)) (V 1 r)) := rfl

theorem exit_one (l : Tape) :
  run 1 (A0 (pre [true,true] l) (pre [true,true,false,true] blank)) =
    some (B1 (J 1 l) (V 2 blank)) := by
  have h : pre [true,false,true] blank = V 2 blank := by
    funext x
    rcases x with _|x
    · rfl
    rcases x with _|x
    · rfl
    rcases x with _|x
    · rfl
    cases x <;> rfl
  rw [← h]
  rfl

attribute [local irreducible] run

/-- For m=4n+3 the zero-corridor exit has a uniform quadratic cost,
    independently of the entire left suffix. -/
theorem exit_mod4_three (n : Nat) (l : Tape) :
  run (216*n*n+476*n+259)
    (A0 (pre [true,true] l) (K (Z (2*(4*n+3)) blank))) =
    some (A0 (pre [true,true] (P (9*(n+1)) (Ones (6*n+5) l))) (cons true blank)) := by
  let k := 12*n+6
  let j := 6*n+3
  let a := 4*n+2
  have h₁ := exit_seed8 l (Z (2*a) blank)
  have hz : Z 2 (Z (2*a) blank) = Z (2*(4*n+3)) blank := by
    rw [show 2*(4*n+3) = 2+2*a by dsimp [a]; omega]
    exact rep_add _ _ _ _
  rw [hz,exit_align] at h₁
  have h₂ := a_sweep 0 a (ZZ (Ones 4 l)) (pre [true,true,false,true] blank)
  simp only [Nat.zero_add] at h₂
  have hP0 (v : Tape) : P 0 v = v := rfl
  rw [hP0] at h₂
  have hk : 3*a = k := by dsimp [a,k]; omega
  rw [hk] at h₂
  have h₃ := exit_one (P k (ZZ (Ones 4 l)))
  have hb : V 2 blank = V 2 (cons false blank) := by
    have hh : cons false blank = blank := by funext x; cases x <;> rfl
    rw [hh]
  rw [hb] at h₃
  have h₄ := b_drain_general 0 2 (P k (ZZ (Ones 4 l))) blank
  have h₅ := b_sweep k (ZZ (Ones 4 l)) (V 2 (cons false (Z 1 blank)))
  rw [Vadd] at h₅
  have h₆ := exit_six (Ones 3 l) (V (k+1) (cons false (Z 1 blank)))
  rw [Vadd] at h₆
  have hh : 1+(k+1) = k+2 := by omega
  rw [hh] at h₆
  have hleft : pre [false,false,true] (Ones 3 l) = ZZ (Ones 4 l) := rfl
  rw [hleft] at h₆
  have h₆end : C1 (cons false (pre [true,true] (Ones 3 l))) (V (k+2) (cons false (Z 1 blank))) =
    C1 (cons false (Ones 5 l)) (cons true (P (k+1) (ZZ (Z 1 blank)))) := by rw [alignV]; rfl
  rw [h₆end] at h₆
  have h₇ := c_sweep (k+1) (cons false (Ones 5 l)) (ZZ (Z 1 blank))
  have hs (v : Tape) : pre [true] v = cons true v := rfl
  rw [hs,two_left_align] at h₇
  have h₈ := c_back (P k (ZZ (Ones 5 l))) (Z 1 blank)
  have htriple (v : Tape) : pre [true,false,false] v = cons true (ZZ v) := rfl
  rw [htriple] at h₈
  have h₉ := defect_drain_iter 0 j (Ones 5 l) (Z 1 blank)
  simp only [Nat.mul_zero,Nat.zero_add] at h₉
  rw [hP0] at h₉
  have hkj : 2*j = k := by dsimp [j,k]; omega
  rw [hkj] at h₉
  have hl : Ones j (Ones 5 l) = J 1 (Ones (6*n+5) l) := by
    rw [j_ones]
    simp only [Ones,rep_add]
    congr 1
    dsimp [j]
    omega
  have hr : Z j (Z 1 blank) = Z (2*(3*n+2)) blank := by
    rw [Z,rep_add]
    congr 1
    dsimp [j]
    omega
  rw [hl,hr] at h₉
  have h₁₀ := even_finish (Ones (6*n+5) l) (Z (2*(3*n+2)) blank)
  rw [z_align] at h₁₀
  have h₁₁ := a_sweep 3 (3*n+2) (Ones (6*n+5) l) (cons true blank)
  have hf : 3+3*(3*n+2) = 9*(n+1) := by omega
  rw [hf] at h₁₁
  have h := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈) h₉) h₁₀) h₁₁
  have hc : 8+14*a+1+(6*(0+2)+9)+2*k+6+4*(k+1)+7+j*(6*j+15)+21+14*(3*n+2) =
      216*n*n+476*n+259 := by
    dsimp [a,k,j]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm (c : Nat) : n*(n*c) = c*(n*n) := by ac_rfl
    simp only [hm]
    omega
  rw [hc] at h
  exact h

/-- Complete counted F return for m=4n+3, with the nested blocks retained. -/
theorem critical_three_return (n : Nat) :
  run (criticalPrefixCost (4*n+3)+innerTotal (18*n+14)+(216*n*n+476*n+259))
    (critical (4*n+3)) =
    some (A0 (pre [true,true] (P (9*(n+1)) (Ones (6*n+5)
      (P (6*(18*n+14)+9) (J (18*n+14) (cons true blank)))))) (cons true blank)) := by
  have h₁ := critical_nested (4*n+3) (18*n+14) 0 (by omega)
  have h₂ := exit_mod4_three n (P (6*(18*n+14)+9) (J (18*n+14) (cons true blank)))
  exact chain h₁ h₂

#print axioms critical_three_return
#print axioms exit_seed8
#print axioms exit_mod4_three
end H215
