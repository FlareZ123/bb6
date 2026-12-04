import H215General
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] run

theorem exit_odd_core (n : Nat) (l : Tape) :
  run (54*n*n+109*n+68)
    (A0 (pre [true,true] l) (K (Z (2*(2*n+1)) blank))) =
    some (A0 (pre [true,true] (P 3 (Ones (3*n+2) l))) (cons true (Z (3*n+1) blank))) := by
  let k := 6*n
  let j := 3*n
  let a := 2*n
  have h₁ := exit_seed8 l (Z (2*a) blank)
  have hz : Z 2 (Z (2*a) blank) = Z (2*(2*n+1)) blank := by
    rw [show 2*(2*n+1) = 2+2*a by dsimp [a]; omega]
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
  have hl : Ones j (Ones 5 l) = J 1 (Ones (3*n+2) l) := by
    rw [j_ones]
    simp only [Ones,rep_add]
    congr 1
    dsimp [j]
    omega
  have hr : Z j (Z 1 blank) = Z (3*n+1) blank := by
    rw [Z,rep_add]
  rw [hl,hr] at h₉
  have h₁₀ := even_finish (Ones (3*n+2) l) (Z (3*n+1) blank)
  have h := chain (chain (chain (chain (chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈) h₉) h₁₀
  have hc : 8+14*a+1+(6*(0+2)+9)+2*k+6+4*(k+1)+7+j*(6*j+15)+21 =
      54*n*n+109*n+68 := by
    dsimp [a,k,j]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm (c : Nat) : n*(n*c) = c*(n*n) := by ac_rfl
    simp only [hm]
    omega
  rw [hc] at h
  exact h

theorem exit_mod4_one_prefix (n : Nat) (l : Tape) :
  run (216*n*n+260*n+68)
    (A0 (pre [true,true] l) (K (Z (2*(4*n+1)) blank))) =
    some (A0 (pre [true,true] (P (9*n+3) (Ones (6*n+2) l))) (pre [true,true,false,true] blank)) := by
  have h₁ := exit_odd_core (2*n) l
  have he : 2*(2*n)+1 = 4*n+1 := by omega
  rw [he] at h₁
  have hu : 3*(2*n)+2 = 6*n+2 := by omega
  rw [hu] at h₁
  have hr : 3*(2*n)+1 = 2*(3*n)+1 := by omega
  rw [hr] at h₁
  have hz : Z (2*(3*n)+1) blank = Z (2*(3*n)) (Z 1 blank) := by
    symm
    exact rep_add _ _ _ _
  rw [hz,z_align] at h₁
  have h₂ := a_sweep 3 (3*n) (Ones (6*n+2) l) (pre [true,true,false,true] blank)
  have hf : 3+3*(3*n) = 9*n+3 := by omega
  rw [hf] at h₂
  have h := chain h₁ h₂
  have ht : 54*(2*n)*(2*n)+109*(2*n)+68+14*(3*n) = 216*n*n+260*n+68 := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm (c : Nat) : n*(n*c) = c*(n*n) := by ac_rfl
    simp only [hm]
    omega
  rw [ht] at h
  exact h

theorem two_forward (k a : Nat) (l r : Tape) :
  run (2*(k+1)+2+4*(k+a+1)+7)
    (B1 (P (k+1) (pre [true,true,false] l)) (V a (cons false r))) =
    some (B1 (P (k+a) (ZZ l)) (K r)) := by
  have h₁ := b_sweep (k+1) (pre [true,true,false] l) (V a (cons false r))
  have h₂ := b_to_c (cons false l) (V (k+1) (V a (cons false r)))
  rw [b_align] at h₂
  have hn : k+1+a = k+a+1 := by omega
  rw [hn] at h₂
  have h₃ := c_sweep (k+a+1) (cons false l) (ZZ r)
  rw [two_left_align] at h₃
  have h₄ := c_back (P (k+a) (ZZ l)) r
  exact chain (chain (chain h₁ h₂) h₃) h₄

theorem exit_second_mod4_two (u k : Nat) (l : Tape) :
  run (3672*u*u+5084*u+1777)
    (A0 (pre [true,true] (P (36*u+21) (Ones (24*u+14) (P (k+1) l)))) (pre [true,true,false,true] blank)) =
    some (A0 (pre [true,true] (P (39*u+27) (Ones (18*u+9) (P k l)))) (cons true blank)) := by
  let a := 36*u+21
  let j := 18*u+11
  let b := 8*u+4
  let tail := P k l
  have h₁ := exit_one (P a (Ones (24*u+14) (P (k+1) l)))
  have hb : V 2 blank = V 2 (cons false blank) := by
    have hh : cons false blank = blank := by funext x; cases x <;> rfl
    rw [hh]
  rw [hb] at h₁
  have h₂ := b_drain_general 0 2 (P a (Ones (24*u+14) (P (k+1) l))) blank
  have he : Ones (24*u+14) (P (k+1) l) = J b (pre [true,true,false,true] tail) := by
    rw [j_ones]
    change Ones (24*u+14) (Ones 0 (P (k+1) l)) = Ones (3*b) (Ones 2 (P (k+1) l))
    simp only [Ones,rep_add]
    congr 1
    dsimp [b]
    omega
  rw [he] at h₁ h₂
  have h₃ := b_drain_general_iter a 2 b (pre [true,true,false,true] tail) (Z 1 blank)
  have hr : Z b (Z 1 blank) = Z (b+1) blank := rep_add _ _ _ _
  rw [hr] at h₃
  have h₄ := two_forward (36*u+20) 2 (cons true tail) (Z (b+1) blank)
  have hA : 36*u+20+1 = a := rfl
  have hJ : 36*u+20+2 = 2*j := by dsimp [j]; omega
  rw [hA,hJ] at h₄
  have h₅ := defect_drain_iter 0 j (cons true tail) (Z (b+1) blank)
  simp only [Nat.zero_add,Nat.mul_zero] at h₅
  have hp0 (v : Tape) : P 0 v = v := rfl
  rw [hp0] at h₂ h₅
  have hL : Ones j (cons true tail) = J 1 (Ones (18*u+9) tail) := by
    rw [j_ones]
    change Ones j (Ones 1 tail) = Ones (3*1) (Ones (18*u+9) tail)
    simp only [Ones,rep_add]
    congr 1
    dsimp [j]
    omega
  have hR : Z j (Z (b+1) blank) = Z (2*(13*u+8)) blank := by
    rw [Z,rep_add]
    congr 1
    dsimp [j,b]
    omega
  rw [hL,hR] at h₅
  have h₆ := even_finish (Ones (18*u+9) tail) (Z (2*(13*u+8)) blank)
  rw [z_align] at h₆
  have h₇ := a_sweep 3 (13*u+8) (Ones (18*u+9) tail) (cons true blank)
  have hf : 3+3*(13*u+8) = 39*u+27 := by omega
  rw [hf] at h₇
  have c₂ := chain h₁ h₂
  have c₃ := chain c₂ h₃
  have c₄ := chain c₃ h₄
  have c₅ := chain c₄ h₅
  have c₆ := chain c₅ h₆
  have h := chain c₆ h₇
  have ht : 1+(6*(0+2)+9)+(6*(a+2)+9)*b+(2*a+2+4*(2*j+1)+7)+j*(6*j+15)+21+14*(13*u+8) =
      3672*u*u+5084*u+1777 := by
    dsimp [a,b,j]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm (c : Nat) : u*(u*c) = c*(u*u) := by ac_rfl
    simp only [hm]
    omega
  rw [ht,← he] at h
  exact h

/-- Exact full return from F(48u+28), including the huge candidate
    at x=1074604 (u=22387). -/
theorem critical_mod48_twentyEight (u : Nat) :
  run (criticalPrefixCost (16*u+9)+innerTotal (72*u+41)+(7128*u*u+9580*u+3229))
    (critical (16*u+9)) =
    some (A0 (pre [true,true] (P (39*u+27) (Ones (18*u+9)
      (P (432*u+254) (J (72*u+41) (cons true blank)))))) (cons true blank)) := by
  have h₁ := critical_nested (16*u+9) (72*u+41) 0 (by omega)
  have h₂ := exit_mod4_one_prefix (4*u+2) (P (6*(72*u+41)+9) (J (72*u+41) (cons true blank)))
  have hm : 4*(4*u+2)+1 = 16*u+9 := by omega
  rw [hm] at h₂
  have hk : 6*(72*u+41)+9 = (432*u+254)+1 := by omega
  have ha : 9*(4*u+2)+3 = 36*u+21 := by omega
  have hb : 6*(4*u+2)+2 = 24*u+14 := by omega
  rw [ha,hb,hk] at h₂
  unfold inner at h₁
  rw [hk] at h₁
  have h₃ := exit_second_mod4_two u (432*u+254) (J (72*u+41) (cons true blank))
  have h := chain (chain h₁ h₂) h₃
  have ht : criticalPrefixCost (16*u+9)+innerTotal (72*u+41)+(216*(4*u+2)*(4*u+2)+260*(4*u+2)+68)+(3672*u*u+5084*u+1777) =
      criticalPrefixCost (16*u+9)+innerTotal (72*u+41)+(7128*u*u+9580*u+3229) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hx (c : Nat) : u*(u*c) = c*(u*u) := by ac_rfl
    simp only [hx]
    omega
  rw [ht] at h
  exact h

#print axioms exit_odd_core
#print axioms exit_mod4_one_prefix
#print axioms exit_second_mod4_two
#print axioms critical_mod48_twentyEight
end H215
