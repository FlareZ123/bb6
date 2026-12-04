import H215Higher
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def inner (i r : Nat) (w : Tape) : Config :=
  A0 (pre [true,true] (P (6*i+9) (J i (cons true blank)))) (V r w)

def innerCost (i : Nat) : Nat := 90*i*i+388*i+552

theorem inner_entry10 (l r : Tape) :
  run 10 (A0 (pre [true,true] l) (V 1 r)) = some (B1 l (K r)) := rfl

theorem inner_mark26 (r : Tape) :
  run 26 (B1 (cons true blank) (V 1 r)) =
    some (A0 (pre [true,true,false,true,false,false,true] blank) (V 1 r)) := rfl

theorem inner_mark73 (r : Tape) :
  run 73 (A0 (pre [true,true,false,true,false,false,true] blank) (V 2 r)) =
    some (A0 (pre [true,true] (P 4 (ZZ (cons true blank)))) (pre [true,true] (cons false r))) := rfl

theorem inner_six (r : Tape) :
  run 6 (B1 (pre [false,false,true] blank) (V 1 r)) =
    some (C1 (cons false (pre [true,true] blank)) (V 1 r)) := rfl

theorem inner_zeroV (n : Nat) (r : Tape) :
  cons false (V n r) = P n (cons false r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cons false (cons true (cons false (V n r))) =
      cons false (cons true (P n (cons false r)))
    rw [ih]

theorem inner_odd_align (n r : Nat) (w : Tape) :
  cons true (Z (2*n+1) (V (r+1) w)) = S (n+1) (V r w) := by
  have he : Z (2*n) (Z 1 (V (r+1) w)) = Z (2*n+1) (V (r+1) w) :=
    rep_add [true,false,true] (2*n) 1 (V (r+1) w)
  rw [← he,z_align]
  change S n (S 1 (V r w)) = S (n+1) (V r w)
  exact rep_add _ _ _ _

theorem inner_one (l r : Tape) :
  run 1 (A0 (pre [true,true] l) (pre [true,true] r)) =
    some (B1 (J 1 l) (cons true r)) := rfl

theorem run_zero_inner (r : Nat) (w : Tape) :
  run 0 (inner 0 r w) = some (inner 0 r w) := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Constant entry from the marked residual-one left tail. -/
theorem critical_seed278 (w : Tape) :
  run 278 (B1 (pre [true,false,true,false,false,true] blank) (V 2 w)) =
    some (inner 0 0 w) := rfl

attribute [local irreducible] run

/-- Two right alternating pairs are consumed per full nested shuttle.
    The right suffix is entirely arbitrary. The left tail is blank. -/
theorem inner_step (i r : Nat) (w : Tape) :
  run (innerCost i) (inner i (r+2) w) = some (inner (i+1) r w) := by
  let a := 6*i+7
  let k := a+2
  let j := 3*i+5
  let u := V (r+1) w
  have h₁ := inner_entry10 (P k (J i (cons true blank))) u
  have h₂ := drain_iter k i (cons true blank) u
  have h₃ := b_sweep k (cons true blank) (K (Z i u))
  have h₄ := inner_mark26 (V (a+1) (K (Z i u)))
  rw [Vadd] at h₄
  have hk₁ : 1+(a+1) = k := by dsimp [k]; omega
  rw [hk₁] at h₄
  have h₅ := inner_mark73 (V a (K (Z i u)))
  rw [Vadd] at h₅
  have hk₂ : 2+a = k := by dsimp [k]; omega
  rw [hk₂] at h₅
  rw [inner_zeroV] at h₅
  have hz : cons false (K (Z i u)) = ZZ (Z (i+1) u) := by
    have hh := rep_add [true,false,true] 1 i u
    have hh' : Z 1 (Z i u) = Z (i+1) u := by
      simpa only [Nat.add_comm] using hh
    exact congrArg ZZ hh'
  rw [hz] at h₅
  let l := P 4 (ZZ (cons true blank))
  have h₆ := inner_one l (P a (ZZ (Z (i+1) u)))
  rw [← alignV] at h₆
  have h₇ := b_drain_general 0 (a+1) l (Z (i+1) u)
  simp only [Nat.zero_add] at h₇
  change run (6*(a+1)+9) (B1 (J 1 l) (V (a+1) (cons false (Z (i+1) u)))) =
    some (B1 l (V (a+1) (cons false (Z 1 (Z (i+1) u))))) at h₇
  have hz₂ : Z 1 (Z (i+1) u) = Z (i+2) u := by
    have hh := rep_add [true,false,true] 1 (i+1) u
    change Z 1 (Z (i+1) u) = Z (1+(i+1)) u at hh
    rw [hh]; congr 1; omega
  rw [hz₂] at h₇
  have h₈ := b_sweep 4 (ZZ (cons true blank)) (V (a+1) (cons false (Z (i+2) u)))
  rw [Vadd] at h₈
  have ha : 4+(a+1) = a+5 := by omega
  rw [ha] at h₈
  have h₉ := inner_six (V (a+4) (cons false (Z (i+2) u)))
  rw [Vadd] at h₉
  have ha₂ : 1+(a+4) = a+5 := by omega
  rw [ha₂] at h₉
  have he₉ : C1 (cons false (pre [true,true] blank)) (V (a+5) (cons false (Z (i+2) u))) =
      C1 (cons false (pre [true,true] blank)) (cons true (P (a+4) (ZZ (Z (i+2) u)))) := by
    rw [alignV]
  rw [he₉] at h₉
  have h₁₀ := c_sweep (a+4) (cons false (pre [true,true] blank)) (ZZ (Z (i+2) u))
  have hsingle (v : Tape) : pre [true] v = cons true v := rfl
  rw [hsingle] at h₁₀
  have he := two_left_align (a+3) (pre [true,true] blank)
  rw [he] at h₁₀
  have h₁₁ := c_back (P (a+3) (ZZ (pre [true,true] blank))) (Z (i+2) u)
  have hj : a+3 = 2*j := by dsimp [a,j]; omega
  rw [hj] at h₁₀ h₁₁
  have htriple (v : Tape) : pre [true,false,false] v = cons true (ZZ v) := rfl
  rw [htriple] at h₁₁
  have h₁₂ := defect_drain_iter 0 j (pre [true,true] blank) (Z (i+2) u)
  simp only [Nat.mul_zero,Nat.zero_add] at h₁₂
  have hp0 (v : Tape) : P 0 v = v := rfl
  rw [hp0] at h₁₂
  have hleft : Ones j (pre [true,true] blank) = J 1 (J (i+1) (cons true blank)) := by
    rw [j_ones,j_ones]
    change Ones j (Ones 2 blank) = Ones 3 (Ones (3*(i+1)) (Ones 1 blank))
    simp only [Ones,rep_add]
    congr 1
    dsimp [j]
    omega
  have hright : Z j (Z (i+2) u) = Z (2*(2*i+3)+1) u := by
    rw [Z,rep_add]
    congr 1
    dsimp [j]
    omega
  rw [hleft,hright] at h₁₂
  have h₁₃ := even_finish (J (i+1) (cons true blank)) (Z (2*(2*i+3)+1) u)
  change run 21 (B1 (ZZ (J 1 (J (i+1) (cons true blank)))) (K (Z (2*(2*i+3)+1) u))) =
    some (A0 (pre [true,true] (P 3 (J (i+1) (cons true blank))))
      (cons true (Z (2*(2*i+3)+1) (V (r+1) w)))) at h₁₃
  rw [inner_odd_align] at h₁₃
  have h₁₄ := a_sweep 3 (2*i+3+1) (J (i+1) (cons true blank)) (V r w)
  have hf : 3+3*(2*i+3+1) = 6*(i+1)+9 := by omega
  rw [hf] at h₁₄
  have c₂ := chain h₁ h₂
  have c₃ := chain c₂ h₃
  have c₄ := chain c₃ h₄
  have c₅ := chain c₄ h₅
  have c₆ := chain c₅ h₆
  have c₇ := chain c₆ h₇
  have c₈ := chain c₇ h₈
  have c₉ := chain c₈ h₉
  have c₁₀ := chain c₉ h₁₀
  have c₁₁ := chain c₁₀ h₁₁
  have c₁₂ := chain c₁₁ h₁₂
  have c₁₃ := chain c₁₂ h₁₃
  have c₁₄ := chain c₁₃ h₁₄
  have hc : 10+(6*k+9)*i+2*k+26+73+1+(6*(a+1)+9)+2*4+6+
    4*(a+4)+7+j*(6*j+15)+21+14*(2*i+3+1) = innerCost i := by
    dsimp [innerCost,k,a,j]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm (c : Nat) : i*(i*c) = c*(i*i) := by ac_rfl
    simp only [hm]
    omega
  rw [hc] at c₁₄
  have hr : V 1 u = V (r+2) w := by
    dsimp [u]
    rw [Vadd]
    congr 1
    omega
  rw [hr] at c₁₄
  have hk : k = 6*i+9 := rfl
  rw [hk] at c₁₄
  exact c₁₄

def innerTotal (t : Nat) : Nat := 30*t*t*t+149*t*t+373*t

theorem innerTotal_succ (t : Nat) :
    innerTotal (t+1) = innerTotal t + innerCost t := by
  unfold innerTotal innerCost
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul]
  have hm (c : Nat) : t*(t*c) = c*(t*t) := by ac_rfl
  simp only [hm]
  omega

/-- Collapse all complete nested shuttles into one cubic-cost run. -/
theorem inner_iter (t r : Nat) (w : Tape) :
  run (innerTotal t) (inner 0 (r+2*t) w) = some (inner t r w) := by
  induction t generalizing r with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,innerTotal]
    exact run_zero_inner r w
  | succ t ih =>
    rw [innerTotal_succ]
    have h₁ := ih (r+2)
    have h₂ := inner_step t r w
    have hh : r+2+2*t = r+2*(t+1) := by omega
    rw [hh] at h₁
    exact chain h₁ h₂

/-- F(3m+1), the expensive section family. -/
def critical (m : Nat) : Config :=
  A0 (pre [true,true] (P (9*m+3) (J (2*m)
    (pre [true,false,true,false,false,true] blank)))) (cons true blank)

def criticalPrefixCost (m : Nat) : Nat := 108*m*m+72*m+294

theorem critical_prefix (m : Nat) :
  run (criticalPrefixCost m) (critical m) =
    some (inner 0 (9*m+1) (K (Z (2*m) blank))) := by
  let k := 9*m+3
  let l := pre [true,false,true,false,false,true] blank
  let w := K (Z (2*m) blank)
  have h₁ := entry (P k (J (2*m) l))
  have h₂ := drain_iter k (2*m) l blank
  have h₃ := b_sweep k l w
  have h₄ := critical_seed278 (V (9*m+1) w)
  rw [Vadd] at h₄
  have hk : 2+(9*m+1) = k := by dsimp [k]; omega
  rw [hk] at h₄
  have h₅ := chain (chain (chain h₁ h₂) h₃) h₄
  have he : inner 0 0 (V (9*m+1) w) = inner 0 (9*m+1) w := by
    unfold inner
    rfl
  rw [he] at h₅
  have ht : 10+(6*k+9)*(2*m)+2*k+278 = criticalPrefixCost m := by
    dsimp [k,criticalPrefixCost]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm (c : Nat) : m*(m*c) = c*(m*m) := by ac_rfl
    simp only [hm]
    omega
  rw [ht] at h₅
  exact h₅

/-- Entire cubic nested phase, stopped at the exact residual right corridor. -/
theorem critical_nested (m t r : Nat) (h : 9*m+1 = r+2*t) :
  run (criticalPrefixCost m + innerTotal t) (critical m) =
    some (inner t r (K (Z (2*m) blank))) := by
  have h₁ := critical_prefix m
  rw [h] at h₁
  exact chain h₁ (inner_iter t r (K (Z (2*m) blank)))

theorem critical_nested_even (n : Nat) :
  run (criticalPrefixCost (2*n+1)+innerTotal (9*n+5)) (critical (2*n+1)) =
    some (inner (9*n+5) 0 (K (Z (2*(2*n+1)) blank))) :=
  critical_nested (2*n+1) (9*n+5) 0 (by omega)

theorem critical_nested_odd (n : Nat) :
  run (criticalPrefixCost (2*n)+innerTotal (9*n)) (critical (2*n)) =
    some (inner (9*n) 1 (K (Z (2*(2*n)) blank))) :=
  critical_nested (2*n) (9*n) 1 (by omega)

#print axioms critical_seed278
#print axioms critical_prefix
#print axioms critical_nested
#print axioms critical_nested_even
#print axioms critical_nested_odd
#print axioms inner_step
#print axioms inner_iter
end H215
