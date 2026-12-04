import H215NestedLast
namespace H215

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- All three residues of a C0 scan before a nonterminal alternating block.
    The untouched right suffix may contain further corridors. -/
theorem c0_nonterminal_zero (k : Nat) (l w : Tape) :
    run 6 (C0 (P (k+2) l) w) =
    some (B1 (P k l) (pre [false,true,false,false] w)) := rfl
theorem c0_nonterminal_one (k : Nat) (l w : Tape) :
    run 1 (C0 (Ones 1 (P k l)) w) =
    some (B1 (P k l) (cons false w)) := rfl
theorem c0_nonterminal_two (k : Nat) (l w : Tape) :
    run 4 (C0 (Ones 2 (P (k+1) l)) w) =
    some (B1 (P k l) (pre [false,true,false,false] w)) := rfl
theorem a_marker1100 (l w : Tape) :
    run 14 (A0 (pre [true,true] l) (pre [true,true,false,false] w)) =
    some (B1 (P 1 l) (K w)) := rfl

theorem ones_one_add (n m : Nat) (h : n+1=m) (l : Tape) :
    Ones n (cons true l) = Ones m l := by
  change Ones n (Ones 1 l) = _
  rw [Ones,rep_add,h]

theorem two_left_marker (l : Tape) :
    pre [true,true,false] (cons true l) = Ones 2 (P 1 l) := rfl

theorem odd_bridge16 (l w : Tape) :
    run 16 (B1 (P 1 (ZZ l)) (K w)) =
    some (C0 (pre [true,true] l) (Z 2 w)) := rfl

attribute [local irreducible] run

/-- The terminal residue-one scan with a nonempty triple prefix generated
    by its own unary block, rather than supplied externally. -/
theorem terminal_one_scan_w (k q a : Nat) (hk : 2≤k+a) (w : Tape) :
    run ((6*(k+a)+9)*(q+1)+2*k+5+(10*(k+a-2)+147))
      (B1 (P k (J (q+1) (cons true blank))) (V a (cons false w))) =
    some (B1 (P (k+a+1) (ZZ (Ones 2 blank))) (K (Z (q+2) w))) := by
  have h₁ := one_zero_block k (q+1) a blank w
  have hl : pre [true,false,false] blank = cons true blank := by
    change cons true (cons false (cons false blank)) = _
    simp only [terminal_one_blank0]
  rw [hl] at h₁
  unfold pushCorridor at h₁
  have h₂ := terminal_one_bridge (k+a-2) (Z q w)
  rw [show k+a-2+3=k+a+1 by omega] at h₂
  have hr : Z 2 (Z q w) = Z (q+2) w := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hr] at h₂
  exact chain h₁ h₂

/-- Odd defect phase preserving an arbitrary right suffix as well as an
    arbitrary left suffix; p counts the unary prefix of that suffix. -/
theorem odd_defect_unary_tail_w (d q p e s : Nat) (h : d+2+p=3*e+s)
    (l w : Tape) :
    run (d*(6*d+21)+16+9*e)
      (B1 (P (2*d+1) (ZZ (Ones p l))) (K (Z q w))) =
    some (C0 (Ones s l) (Z (e+d+q+2) w)) := by
  have h₁ := defect_drain_iter 1 d (Ones p l) (Z q w)
  rw [show 1+2*d=2*d+1 by omega,show 6*1+6*d+15=6*d+21 by omega] at h₁
  have h₂ := odd_bridge16 (Ones d (Ones p l)) (Z d (Z q w))
  have hL : pre [true,true] (Ones d (Ones p l)) = J e (Ones s l) := by
    change Ones 2 (Ones d (Ones p l)) = J e (Ones s l)
    rw [j_ones]
    simp only [Ones,rep_add]
    congr 1
    omega
  rw [hL] at h₂
  have h₃ := c0_drain_iter 0 e (Ones s l) (Z 2 (Z d (Z q w)))
  simp only [Nat.mul_zero,Nat.zero_add] at h₃
  change run (9*e) (C0 (J e (Ones s l)) (Z 2 (Z d (Z q w)))) =
    some (C0 (Ones s l) (Z e (Z 2 (Z d (Z q w))))) at h₃
  have hr : Z e (Z 2 (Z d (Z q w))) = Z (e+d+q+2) w := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hr] at h₃
  exact chain (chain h₁ h₂) h₃

theorem c0_exit_w (s a : Nat) (hs : s≤2) (w : Tape) :
    run (c0Cost s+14*a)
      (C0 (Ones s blank) (Z (c0Eat s+2*a) w)) =
    some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s))) (cons true w)) := by
  have h₁ := c0_terminal s hs (Z (2*a) w)
  have hr : Z (c0Eat s) (Z (2*a) w) = Z (c0Eat s+2*a) w := rep_add _ _ _ _
  rw [hr,z_align] at h₁
  exact chain h₁ (a_sweep (c0Base s) a (c0Tail s) (cons true w))

def oddMClock (n : Nat) : Nat :=
  criticalPrefixCost (4*n+1)+innerTotal (18*n+5)+(216*n*n+260*n+68)

theorem critical_odd_m_prefix (n : Nat) :
    run (oddMClock n) (critical (4*n+1)) =
    some (A0 (pre [true,true] (P (9*n+3) (Ones (6*n+2)
      (P (108*n+39) (J (18*n+5) (cons true blank)))))) (cons true (Z 1 blank))) := by
  have h₁ := critical_nested (4*n+1) (18*n+5) 0 (by omega)
  have h₂ := exit_mod4_one_prefix n (P (6*(18*n+5)+9) (J (18*n+5) (cons true blank)))
  unfold inner at h₁
  rw [show 6*(18*n+5)+9=108*n+39 by omega] at h₁ h₂
  exact chain h₁ h₂

/-- The whole m=8v+1 branch, v≥1, generalizing the old m=16u+9 branch. -/
theorem critical_mod8_one (v a r : Nat) (hv : 1≤v) (h : 13*v+3=2*a+r) :
    run (oddMClock (2*v)+
      (22+(12*(9*v+1)+27)*(4*v+1)+(9*v+1)*(6*(9*v+1)+27)+38+14*a))
      (critical (8*v+1)) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (9*v)
      (P (216*v+38) (J (36*v+5) (cons true blank)))))) (cons true (Z r blank))) := by
  let l := P (216*v+38) (J (36*v+5) (cons true blank))
  have h₁ := critical_odd_m_prefix (2*v)
  have hL : Ones (6*(2*v)+2) (P (108*(2*v)+39) (J (18*(2*v)+5) (cons true blank))) =
      J (4*v) (pre [true,true,false] (cons true l)) := by
    rw [j_ones (4*v)]
    have hP : P (108*(2*v)+39) (J (18*(2*v)+5) (cons true blank)) = P 1 l := by
      dsimp [l]
      rw [Padd,show 108*(2*v)+39=1+(216*v+38) by omega,show 18*(2*v)+5=36*v+5 by omega]
    rw [hP]
    rw [two_left_marker]
    exact (congrArg (fun n => Ones n (P 1 l)) (by omega : 6*(2*v)+2=3*(4*v)+2)).trans (rep_add [true] (3*(4*v)) 2 (P 1 l)).symm
  rw [hL,show 4*(2*v)+1=8*v+1 by omega,show 9*(2*v)+3=2*(9*v+1)+1 by omega] at h₁
  have h₂ := residual_two_return (9*v+1) (4*v) a r (by omega) (by omega) (cons true l)
  have hL₂ := ones_one_add (9*v+1-2) (9*v) (by omega) l
  rw [hL₂] at h₂
  exact chain h₁ h₂

#print axioms c0_nonterminal_zero
#print axioms c0_nonterminal_one
#print axioms c0_nonterminal_two
#print axioms a_marker1100
#print axioms terminal_one_scan_w
#print axioms odd_defect_unary_tail_w
#print axioms c0_exit_w
#print axioms critical_odd_m_prefix
#print axioms critical_mod8_one
end H215
