import H215Nonterminal
namespace H215

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
theorem one_cons_eq (l : Tape) : Ones 1 l = cons true l := rfl
attribute [local irreducible] run

def mod8FivePrefixClock (v : Nat) : Nat :=
  oddMClock (2*v+1)+22+(108*v+93)*(4*v+3)+
    ((9*v+5)*(6*(9*v+5)+33)+39+9*(3*v+3))

/-- The difficult m=8v+5 branch first enters a nonterminal C0 scan.
    This is an exact counted family for every v≥0. -/
theorem critical_mod8_five_prefix (v : Nat) :
    run (mod8FivePrefixClock v) (critical (8*v+5)) =
    some (C0 (P (216*v+146) (J (36*v+23) (cons true blank)))
      (Z (16*v+14) blank)) := by
  let l := P (216*v+146) (J (36*v+23) (cons true blank))
  have h₁ := critical_odd_m_prefix (2*v+1)
  have hL : Ones (6*(2*v+1)+2)
      (P (108*(2*v+1)+39) (J (18*(2*v+1)+5) (cons true blank))) =
      J (4*v+2) (pre [true,true,false] (cons true l)) := by
    rw [j_ones (4*v+2)]
    have hP : P (108*(2*v+1)+39) (J (18*(2*v+1)+5) (cons true blank)) = P 1 l := by
      dsimp [l]
      rw [Padd,show 108*(2*v+1)+39=1+(216*v+146) by omega,
        show 18*(2*v+1)+5=36*v+23 by omega]
    rw [hP,two_left_marker]
    exact (congrArg (fun n => Ones n (P 1 l))
      (by omega : 6*(2*v+1)+2=3*(4*v+2)+2)).trans
        (rep_add [true] (3*(4*v+2)) 2 (P 1 l)).symm
  rw [hL,show 4*(2*v+1)+1=8*v+5 by omega,show 9*(2*v+1)+3=18*v+12 by omega] at h₁
  have h₂ := residual_drain (18*v+12) (4*v+2) (pre [true,true,false] (cons true l))
  rw [show 6*(18*v+12+2)+9=108*v+93 by omega] at h₂
  have h₃ := two_general (18*v+11) 2 (cons true l) (Z (4*v+2+1) blank)
  rw [show 18*v+11+1=18*v+12 by omega,show 6*(18*v+11+2+1)+9=108*v+93 by omega] at h₃
  have hR : Z 1 (Z (4*v+2+1) blank) = Z (4*v+3+1) blank := by
    simp only [Z,rep_add]; congr 1; omega
  rw [hR] at h₃
  have h₄ := residual_odd_phase (9*v+5) (4*v+3) 1 (3*v+3) 0 (by omega) l
  rw [show 2*(9*v+5)+1=18*v+11 by omega,show 3*v+3+(9*v+5)+(4*v+3)+3=16*v+14 by omega] at h₄
  have h₁₂ := chain h₁ h₂
  have h₁₃ := chain h₁₂ h₃
  rw [one_cons_eq] at h₄
  have h := chain h₁₃ h₄
  have ht : oddMClock (2*v+1)+(22+(108*v+93)*(4*v+2))+(108*v+93)+
      ((9*v+5)*(6*(9*v+5)+33)+39+9*(3*v+3)) = mod8FivePrefixClock v := by
    unfold mod8FivePrefixClock
    simp only [show 4*v+3=(4*v+2)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  rw [ht] at h
  exact h

def specialFiveCost (v : Nat) : Nat :=
  mod8FivePrefixClock v+6+
    ((6*(216*v+144+0)+9)*(36*v+22+1)+2*(216*v+144)+5+
      (10*(216*v+144+0-2)+147))+
    ((108*v+72)*(6*(108*v+72)+21)+16+9*(36*v+25))+
    (c0Cost 1+14*(90*v+61))+14+
    ((135*v+92)*(6*(135*v+92)+21)+16+9*(45*v+31)+c0Cost 2+14*(98*v+68))

/-- Full return of every F(24v+16), the m=8v+5 critical family. -/
theorem critical_mod8_five (v : Nat) :
    run (specialFiveCost v) (critical (8*v+5)) =
    some (A0 (pre [true,true] (P (294*v+204) (c0Tail 2))) (cons true (Z 1 blank))) := by
  let w := pre [true,false,false] (Z (16*v+14) blank)
  have h₁ := critical_mod8_five_prefix v
  have h₂ := c0_nonterminal_zero (216*v+144) (J (36*v+23) (cons true blank)) (Z (16*v+14) blank)
  rw [show 216*v+144+2=216*v+146 by omega] at h₂
  have h₃ := terminal_one_scan_w (216*v+144) (36*v+22) 0 (by omega) w
  rw [show 36*v+22+1=36*v+23 by omega,show 216*v+144+0+1=216*v+145 by omega,
    show 36*v+22+2=36*v+24 by omega] at h₃
  have h₄ := odd_defect_unary_tail_w (108*v+72) (36*v+24) 2 (36*v+25) 1 (by omega) blank w
  rw [show 2*(108*v+72)+1=216*v+145 by omega,
    show 36*v+25+(108*v+72)+(36*v+24)+2=180*v+123 by omega] at h₄
  have h₅ := c0_exit_w 1 (90*v+61) (by omega) w
  change run (c0Cost 1+14*(90*v+61)) (C0 (Ones 1 blank) (Z (1+2*(90*v+61)) w)) =
    some (A0 (pre [true,true] (P (1+3*(90*v+61)) (c0Tail 1))) (cons true w)) at h₅
  rw [show 1+2*(90*v+61)=180*v+123 by omega,show 1+3*(90*v+61)=270*v+184 by omega] at h₅
  have h₆ := a_marker1100 (P (270*v+184) (c0Tail 1)) (Z (16*v+14) blank)
  rw [Padd,show 1+(270*v+184)=270*v+185 by omega] at h₆
  have h₇ := odd_unary_tail_exit (135*v+92) (16*v+14) 1 (45*v+31) 2 (98*v+68) 1
    (by omega) (by omega) (by simp [c0Eat]; omega)
  rw [show 2*(135*v+92)+1=270*v+185 by omega] at h₇
  change run _ (B1 (P (270*v+185) (c0Tail 1)) (K (Z (16*v+14) blank))) =
    some (A0 (pre [true,true] (P (0+3*(98*v+68)) (c0Tail 2))) (cons true (Z 1 blank))) at h₇
  rw [show 0+3*(98*v+68)=294*v+204 by omega] at h₇
  have h := chain (chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆) h₇
  unfold specialFiveCost
  rw [show 36*v+22+1=36*v+23 by omega]
  exact h

#print axioms critical_mod8_five_prefix
#print axioms critical_mod8_five
end H215
