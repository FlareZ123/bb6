import H215Parity
namespace H215

def c0Tail (s : Nat) : Tape :=
  if s=2 then pre [false,false,true,true,true,true,false,true,false,false,true] blank
  else pre [false,false,true] blank

def c0Base (s : Nat) : Nat := if s=2 then 0 else 1
def c0Eat (s : Nat) : Nat := if s=2 then 2 else 1
def c0Cost (s : Nat) : Nat := if s=2 then 35 else if s=1 then 22 else 24

theorem c0_terminal (s : Nat) (hs : s≤2) (w : Tape) :
    run (c0Cost s) (C0 (Ones s blank) (Z (c0Eat s) w)) =
    some (A0 (pre [true,true] (P (c0Base s) (c0Tail s))) (cons true w)) := by
  have hh : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hh with rfl|rfl|rfl
  · rfl
  · rfl
  · rfl

theorem c0_exit (s a r : Nat) (hs : s≤2) :
    run (c0Cost s+14*a)
      (C0 (Ones s blank) (Z (c0Eat s+2*a+r) blank)) =
    some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s)))
      (cons true (Z r blank))) := by
  have h₁ := c0_terminal s hs (Z (2*a) (Z r blank))
  have hr : Z (c0Eat s) (Z (2*a) (Z r blank)) =
    Z (c0Eat s+2*a+r) blank := by simp only [Z,rep_add]; congr 1; omega
  rw [hr,z_align] at h₁
  exact chain h₁ (a_sweep (c0Base s) a (c0Tail s) (cons true (Z r blank)))

/-- All terminal C0 cases of the odd defect phase, for a blank left suffix.
    Choosing r=0 gives a complete section return; r=1 leaves one triple. -/
theorem odd_defect_blank_exit (d q e s a r : Nat) (hs : s≤2)
    (h : d+2=3*e+s) (ht : e+d+q+2=c0Eat s+2*a+r) :
    run (d*(6*d+21)+16+9*e+c0Cost s+14*a)
      (B1 (P (2*d+1) (ZZ blank)) (K (Z q blank))) =
    some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s)))
      (cons true (Z r blank))) := by
  have h₁ := odd_defect_general d q e s h blank
  rw [ht] at h₁
  have h₂ := c0_exit s a r hs
  have h₃ := chain h₁ h₂
  rw [show d*(6*d+21)+16+9*e+(c0Cost s+14*a) =
    d*(6*d+21)+16+9*e+c0Cost s+14*a by omega] at h₃
  exact h₃

#print axioms c0_terminal
#print axioms c0_exit
#print axioms odd_defect_blank_exit

/-- Odd defect with a unary terminal tail; includes pure and marked edges. -/
theorem odd_defect_unary_tail (d q p e s : Nat) (h : d+2+p=3*e+s) :
    run (d*(6*d+21)+16+9*e)
      (B1 (P (2*d+1) (ZZ (Ones p blank))) (K (Z q blank))) =
    some (C0 (Ones s blank) (Z (e+d+q+2) blank)) := by
  have h₁ := defect_drain_iter 1 d (Ones p blank) (Z q blank)
  rw [show 1+2*d = 2*d+1 by omega,show 6*1+6*d+15=6*d+21 by omega] at h₁
  have h₂ : run 16 (B1 (P 1 (ZZ (Ones d (Ones p blank)))) (K (Z d (Z q blank)))) =
    some (C0 (pre [true,true] (Ones d (Ones p blank))) (Z 2 (Z d (Z q blank)))) := rfl
  have hL : pre [true,true] (Ones d (Ones p blank)) = J e (Ones s blank) := by
    change Ones 2 (Ones d (Ones p blank)) = J e (Ones s blank)
    rw [j_ones]
    simp only [Ones,rep_add]
    congr 1
    omega
  rw [hL] at h₂
  have h₃ := c0_drain_iter 0 e (Ones s blank) (Z 2 (Z d (Z q blank)))
  simp only [Nat.mul_zero,Nat.zero_add] at h₃
  change run (9*e) (C0 (J e (Ones s blank)) (Z 2 (Z d (Z q blank)))) =
    some (C0 (Ones s blank) (Z e (Z 2 (Z d (Z q blank))))) at h₃
  have hr : Z e (Z 2 (Z d (Z q blank))) = Z (e+d+q+2) blank := by
    simp only [Z,rep_add]
    congr 1
    omega
  rw [hr] at h₃
  exact chain (chain h₁ h₂) h₃

theorem odd_unary_tail_exit (d q p e s a r : Nat) (hs : s≤2)
    (h : d+2+p=3*e+s) (ht : e+d+q+2=c0Eat s+2*a+r) :
    run (d*(6*d+21)+16+9*e+c0Cost s+14*a)
      (B1 (P (2*d+1) (ZZ (Ones p blank))) (K (Z q blank))) =
    some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s)))
      (cons true (Z r blank))) := by
  have h₁ := odd_defect_unary_tail d q p e s h
  rw [ht] at h₁
  have h₂ := c0_exit s a r hs
  have h₃ := chain h₁ h₂
  rw [show d*(6*d+21)+16+9*e+(c0Cost s+14*a) =
    d*(6*d+21)+16+9*e+c0Cost s+14*a by omega] at h₃
  exact h₃

theorem odd_section_zero_tail (d q p e s a r : Nat) (hs : s≤2)
    (h : d+2+p=3*e+s) (ht : e+d+q+2=c0Eat s+2*a+r) :
    run (10+(12*d+15)*q+d*(6*d+21)+16+9*e+c0Cost s+14*a)
      (A0 (pre [true,true] (P (2*d+1) (J q (ZZ (Ones p blank))))) (cons true blank)) =
    some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s)))
      (cons true (Z r blank))) := by
  have h₁ := chain (entry (P (2*d+1) (J q (ZZ (Ones p blank))))) (drain_iter (2*d+1) q (ZZ (Ones p blank)) blank)
  have h₂ := odd_unary_tail_exit d q p e s a r hs h ht
  have h₃ := chain h₁ h₂
  have hcost : 10+(6*(2*d+1)+9)*q+(d*(6*d+21)+16+9*e+c0Cost s+14*a) =
    10+(12*d+15)*q+d*(6*d+21)+16+9*e+c0Cost s+14*a := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [hcost] at h₃
  exact h₃

#print axioms odd_section_zero_tail
end H215
