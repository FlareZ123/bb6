import H215Exit
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- Two-sided double-zero-defect shuttle with arbitrary suffixes. -/
theorem defect_general (k a : Nat) (l r : Tape) :
  run (6*(k+a)+21) (B1 (P (k+2) (ZZ l)) (V a (cons false r))) =
    some (B1 (P k (ZZ (cons true l))) (V a (cons false (Z 1 r)))) := by
  have h₁ := b_sweep (k+2) (ZZ l) (V a (cons false r))
  rw [Vadd] at h₁
  have hk : k+2+a = k+a+2 := by omega
  rw [hk] at h₁
  have h₂ := b1_b0_00 l (V (k+a+2) (cons false r))
  have h₃ := b0_c1_10 l (V (k+a+2) (cons false r))
  have h₄ := c1_skip010 (cons true l) (V (k+a+1) (cons false r))
  change run 3 (C1 (cons true l) (cons false (V (k+a+2) (cons false r)))) =
    some (C1 (P 1 l) (V (k+a+2) (cons false r))) at h₄
  have hpre := chain (chain (chain h₁ h₂) h₃) h₄
  have he : V (k+a+2) (cons false r) =
    cons true (P (k+a+1) (ZZ r)) := alignV (k+a+1) r
  rw [he] at hpre
  have h₅ := c_sweep (k+a+1) (P 1 l) (ZZ r)
  rw [alternating_return_left] at h₅
  have h₆ := c_back (P (k+a) (ZZ (cons true l))) r
  have hP : P a (P k (ZZ (cons true l))) = P (k+a) (ZZ (cons true l)) := by
    rw [Padd,Nat.add_comm]
  have h₇ := b_sweep a (P k (ZZ (cons true l))) (K r)
  rw [hP] at h₇
  have hK : K r = cons false (Z 1 r) := rfl
  rw [hK] at h₇
  have h := chain (chain (chain hpre h₅) h₆) h₇
  have ht : 2*(k+2)+2+1+3+4*(k+a+1)+7+2*a = 6*(k+a)+21 := by omega
  rw [ht] at h
  exact h

theorem defect_general_iter (k a j : Nat) (l r : Tape) :
  run (j*(6*(k+a)+6*j+15)) (B1 (P (k+2*j) (ZZ l)) (V a (cons false r))) =
    some (B1 (P k (ZZ (Ones j l))) (V a (cons false (Z j r)))) := by
  induction j generalizing l r with
  | zero => simp [run,rep]
  | succ j ih =>
    have hn : k+2*(j+1) = (k+2*j)+2 := by omega
    rw [hn]
    have h := chain (defect_general (k+2*j) a l r) (ih (cons true l) (Z 1 r))
    have hL := rep_snoc [true] j l
    change Ones j (cons true l) = Ones (j+1) l at hL
    have hR := rep_snoc [true,false,true] j r
    change Z j (Z 1 r) = Z (j+1) r at hR
    rw [hL,hR] at h
    have ht : (6*((k+2*j)+a)+21)+j*(6*(k+a)+6*j+15) =
      (j+1)*(6*(k+a)+6*(j+1)+15) := by
      simp only [Nat.mul_add,Nat.mul_succ,Nat.succ_mul]
      omega
    rw [ht] at h
    exact h

/-- Remove the two residual unary cells in an arbitrary right corridor. -/
theorem two_general (k a : Nat) (l r : Tape) :
  run (6*(k+a+1)+9) (B1 (P (k+1) (pre [true,true,false] l)) (V a (cons false r))) =
    some (B1 (P k (ZZ l)) (V a (cons false (Z 1 r)))) := by
  have h₁ := b_sweep (k+1) (pre [true,true,false] l) (V a (cons false r))
  have h₂ := b_to_c (cons false l) (V (k+1) (V a (cons false r)))
  rw [b_align] at h₂
  have hn : k+1+a = k+a+1 := by omega
  rw [hn] at h₂
  have h₃ := c_sweep (k+a+1) (cons false l) (ZZ r)
  rw [two_left_align] at h₃
  have h₄ := c_back (P (k+a) (ZZ l)) r
  have hP : P a (P k (ZZ l)) = P (k+a) (ZZ l) := by rw [Padd,Nat.add_comm]
  have h₅ := b_sweep a (P k (ZZ l)) (K r)
  rw [hP] at h₅
  have hK : K r = cons false (Z 1 r) := rfl
  rw [hK] at h₅
  have h := chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅
  have ht : 2*(k+1)+2+4*(k+a+1)+7+2*a = 6*(k+a+1)+9 := by omega
  rw [ht] at h
  exact h

theorem innerTotal_mono (i t : Nat) : innerTotal i ≤ innerTotal (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ,innerTotal_succ]
    omega

theorem inner_iter_from (i t r : Nat) (w : Tape) :
  run (innerTotal (i+t)-innerTotal i) (inner i (r+2*t) w) =
    some (inner (i+t) r w) := by
  induction t generalizing r with
  | zero => simp [run]
  | succ t ih =>
    have h₁ := ih (r+2)
    have h₂ := inner_step (i+t) r w
    have hh : r+2+2*t = r+2*(t+1) := by omega
    rw [hh] at h₁
    have h := chain h₁ h₂
    have hm := innerTotal_mono i t
    have ht : innerTotal (i+t)-innerTotal i+innerCost (i+t) =
      innerTotal (i+(t+1))-innerTotal i := by
      rw [Nat.add_succ,innerTotal_succ]
      omega
    rw [ht] at h
    exact h

#print axioms defect_general_iter
#print axioms two_general
#print axioms inner_iter_from
end H215
