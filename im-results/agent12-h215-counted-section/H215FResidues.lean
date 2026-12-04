import H215OneBlocks
namespace H215

def markTail : Tape := ZZ (cons true blank)

def fEdge (x : Nat) : Config :=
  A0 (pre [true,true] (P (3*x) (Ones (2*x-1) (P 1 markTail)))) (cons true blank)

def fLeftTwo (m : Nat) : Nat := 10+(6*(9*m+6)+9)*(2*m+1)
def fLeftZero (m : Nat) : Nat := 10+(6*(9*m+9)+9)*(2*m+2)

theorem marked_c0_two (w : Tape) :
    run 32 (C0 (Ones 2 markTail) (Z 1 w)) =
    some (A0 (pre [true,true] (P 1 markTail)) (pre [false,true,false,false] (Z 1 w))) := rfl

theorem marked_exit20 (l w : Tape) :
    run 20 (A0 (pre [true,true] l) (pre [false,true,false,false] (Z 1 w))) =
    some (A0 (pre [true,true] (P 3 l)) (cons true w)) := rfl

attribute [local irreducible] run

theorem f_two_prefix (m : Nat) :
    run (fLeftTwo m) (fEdge (3*m+2)) =
    some (B1 (P (9*m+7) markTail) (K (Z (2*m+1) blank))) := by
  have h := edge_drain (9*m+6) (2*m+1) (P 1 markTail)
  rw [Padd] at h
  have hL : J (2*m+1) (P 1 markTail) = Ones (2*(3*m+2)-1) (P 1 markTail) := by
    rw [j_ones]; congr 1; omega
  rw [hL] at h
  unfold fLeftTwo fEdge
  rw [show 3*(3*m+2)=9*m+6 by omega,show 9*m+6+1=9*m+7 by omega] at *
  exact h

theorem f_zero_prefix (m : Nat) :
    run (fLeftZero m) (fEdge (3*(m+1))) =
    some (B1 (P (9*m+8) (ZZ (cons true markTail))) (K (Z (2*m+2) blank))) := by
  let k := 9*m+9
  let q := 2*m+1
  let l := cons true markTail
  have h₁ := edge_drain k q (pre [true,true,false] l)
  have hL : J q (pre [true,true,false] l) = Ones (2*(3*(m+1))-1) (P 1 markTail) := by
    rw [j_ones]
    change Ones (3*q) (Ones 2 (P 1 markTail)) = Ones (2*(3*(m+1))-1) (P 1 markTail)
    simp only [Ones,rep_add]
    congr 1
    dsimp [q]; omega
  rw [hL] at h₁
  have h₂ := two_general (9*m+8) 0 l (Z 1 (Z q blank))
  change run (6*(9*m+8+0+1)+9)
    (B1 (P (9*m+8+1) (pre [true,true,false] l)) (K (Z q blank))) =
    some (B1 (P (9*m+8) (ZZ l)) (K (Z 1 (Z q blank)))) at h₂
  have hk : 9*m+8+1=k := by dsimp [k] <;> omega
  have hc : 6*(9*m+8+0+1)+9=6*k+9 := by dsimp [k] <;> omega
  rw [hk,hc] at h₂
  have hR : Z 1 (Z q blank) = Z (2*m+2) blank := by
    simp only [Z,rep_add]
    congr 1
    dsimp [q]; omega
  rw [hR] at h₂
  have h := chain h₁ h₂
  have ht : 10+(6*k+9)*q+(6*k+9)=fLeftZero m := by
    unfold fLeftZero
    dsimp [k,q]
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  rw [ht] at h
  unfold fEdge
  rw [show 3*(3*(m+1))=k by dsimp [k] <;> omega]
  exact h

/-- F(6n+5) has a complete alternating/unary return with at most one
    residual right triple. -/
theorem f_mod6_five (n a r : Nat) (h : 13*n+11=2*a+r) :
    run (fLeftTwo (2*n+1)+(9*n+8)*(6*(9*n+8)+15)+21+14*a)
      (fEdge (6*n+5)) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (9*n+6) blank)))
      (cons true (Z r blank))) := by
  have h₁ := f_two_prefix (2*n+1)
  have h₂ := even_defect_general (9*n+8) (4*n+3) a r (by omega) (by omega) (Ones 1 blank)
  change run _ (B1 (P (2*(9*n+8)) markTail) (K (Z (4*n+3) blank))) = _ at h₂
  have hL : Ones (9*n+8-3) (Ones 1 blank) = Ones (9*n+6) blank := by
    simp only [Ones,rep_add]; congr 1 <;> omega
  rw [hL] at h₂
  rw [show 3*(2*n+1)+2=6*n+5 by omega,show 9*(2*n+1)+7=2*(9*n+8) by omega,
    show 2*(2*n+1)+1=4*n+3 by omega] at h₁
  have h₃ := chain h₁ h₂
  rw [show fLeftTwo (2*n+1)+((9*n+8)*(6*(9*n+8)+15)+21+14*a) =
    fLeftTwo (2*n+1)+(9*n+8)*(6*(9*n+8)+15)+21+14*a by omega] at h₃
  exact h₃

/-- F(6n+3), with its marker retained and parity of the right accumulator explicit. -/
theorem f_mod6_three (n a r : Nat) (h : 13*n+6=2*a+r) :
    run (fLeftZero (2*n)+(9*n+4)*(6*(9*n+4)+15)+21+14*a)
      (fEdge (6*n+3)) =
    some (A0 (pre [true,true] (P (3*a+3) (Ones (9*n+2) markTail)))
      (cons true (Z r blank))) := by
  have h₁ := f_zero_prefix (2*n)
  have h₂ := even_defect_general (9*n+4) (4*n+2) a r (by omega) (by omega) (Ones 1 markTail)
  change run _ (B1 (P (2*(9*n+4)) (ZZ (cons true markTail))) (K (Z (4*n+2) blank))) = _ at h₂
  have hL : Ones (9*n+4-3) (Ones 1 markTail) = Ones (9*n+2) markTail := by
    simp only [Ones,rep_add]; congr 1 <;> omega
  rw [hL] at h₂
  rw [show 3*(2*n+1)=6*n+3 by omega,show 9*(2*n)+8=2*(9*n+4) by omega,
    show 2*(2*n)+2=4*n+2 by omega] at h₁
  have h₃ := chain h₁ h₂
  rw [show fLeftZero (2*n)+((9*n+4)*(6*(9*n+4)+15)+21+14*a) =
    fLeftZero (2*n)+(9*n+4)*(6*(9*n+4)+15)+21+14*a by omega] at h₃
  exact h₃

/-- F(6n+2) first reaches the marked residual-right section. -/
theorem f_mod6_two_partial (n : Nat) :
    run (fLeftTwo (2*n)+(9*n+3)*(6*(9*n+3)+21)+16+9*(3*n+2)+24+14*(8*n+3))
      (fEdge (6*n+2)) =
    some (A0 (pre [true,true] (P (24*n+10) markTail)) (cons true (Z 1 blank))) := by
  have h₁ := f_two_prefix (2*n)
  have h₂ := odd_unary_tail_exit (9*n+3) (4*n+1) 1 (3*n+2) 0 (8*n+3) 1 (by omega)
    (by omega) (by simp [c0Eat]; omega)
  change run _ (B1 (P (2*(9*n+3)+1) markTail) (K (Z (4*n+1) blank))) = _ at h₂
  simp only [c0Cost,c0Base,c0Tail] at h₂
  have hk : 1+3*(8*n+3)=24*n+10 := by omega
  change run ((9*n+3)*(6*(9*n+3)+21)+16+9*(3*n+2)+24+14*(8*n+3))
    (B1 (P (2*(9*n+3)+1) markTail) (K (Z (4*n+1) blank))) =
    some (A0 (pre [true,true] (P (1+3*(8*n+3)) markTail)) (cons true (Z 1 blank))) at h₂
  rw [hk] at h₂
  rw [show 3*(2*n)+2=6*n+2 by omega,show 9*(2*n)+7=2*(9*n+3)+1 by omega,
    show 2*(2*n)+1=4*n+1 by omega] at h₁
  have h₃ := chain h₁ h₂
  rw [show fLeftTwo (2*n)+((9*n+3)*(6*(9*n+3)+21)+16+9*(3*n+2)+24+14*(8*n+3)) =
    fLeftTwo (2*n)+(9*n+3)*(6*(9*n+3)+21)+16+9*(3*n+2)+24+14*(8*n+3) by omega] at h₃
  exact h₃

theorem f_mod6_two (n : Nat) :
    run (fLeftTwo (2*n)+(9*n+3)*(6*(9*n+3)+21)+16+9*(3*n+2)+24+14*(8*n+3)
      +(22+(12*n+5)*(6*(12*n+5)+27)+38+14*(6*n+3)))
      (fEdge (6*n+2)) =
    some (A0 (pre [true,true] (P (18*n+12) (Ones (12*n+4) blank))) (cons true blank)) := by
  have h₁ := f_mod6_two_partial n
  have h₂ := residual_even_return (12*n+5) 0 (6*n+3) 0 (by omega) (by omega) (Ones 1 blank)
  change run (22+(12*n+5)*(6*(12*n+5)+27)+38+14*(6*n+3))
    (A0 (pre [true,true] (P (2*(12*n+5)) markTail)) (cons true (Z 1 blank))) =
    some (A0 (pre [true,true] (P (3*(6*n+3)+3) (Ones (12*n+5-2) (Ones 1 blank)))) (cons true blank)) at h₂
  have hL : Ones (12*n+5-2) (Ones 1 blank) = Ones (12*n+4) blank := by
    simp only [Ones,rep_add]; congr 1 <;> omega
  rw [hL,show 2*(12*n+5)=24*n+10 by omega,show 3*(6*n+3)+3=18*n+12 by omega] at h₂
  exact chain h₁ h₂

/-- F(6n+6) returns directly to a single marked alternating block. -/
theorem f_mod6_zero (n : Nat) :
    run (fLeftZero (2*n+1)+(9*n+8)*(6*(9*n+8)+21)+16+9*(3*n+3)+32+20+14*(8*n+8))
      (fEdge (6*n+6)) = some (markedEdge (24*n+28)) := by
  have h₁ := f_zero_prefix (2*n+1)
  have h₂ := odd_defect_general (9*n+8) (4*n+4) (3*n+3) 1 (by omega) (cons true markTail)
  change run _ _ = some (C0 (Ones 2 markTail) (Z ((3*n+3)+(9*n+8)+(4*n+4)+2) blank)) at h₂
  have hR : Z 1 (Z (2*(8*n+8)) blank) = Z ((3*n+3)+(9*n+8)+(4*n+4)+2) blank := by
    simp only [Z,rep_add]; congr 1; omega
  rw [← hR] at h₂
  rw [show 3*(2*n+1+1)=6*n+6 by omega,show 9*(2*n+1)+8=2*(9*n+8)+1 by omega,
    show 2*(2*n+1)+2=4*n+4 by omega] at h₁
  have h₃ := marked_c0_two (Z (2*(8*n+8)) blank)
  have h₄ := marked_exit20 (P 1 markTail) (Z (2*(8*n+8)) blank)
  rw [Padd,z_align] at h₄
  have h₅ := a_sweep 4 (8*n+8) markTail (cons true blank)
  rw [show 4+3*(8*n+8)=24*n+28 by omega] at h₅
  have h := chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅
  rw [show fLeftZero (2*n+1)+((9*n+8)*(6*(9*n+8)+21)+16+9*(3*n+3))+32+20+14*(8*n+8) =
    fLeftZero (2*n+1)+(9*n+8)*(6*(9*n+8)+21)+16+9*(3*n+3)+32+20+14*(8*n+8) by omega] at h
  exact h

#print axioms f_two_prefix
#print axioms f_zero_prefix
#print axioms f_mod6_five
#print axioms f_mod6_three
#print axioms f_mod6_two
#print axioms f_mod6_zero

/-- Total positive return on the four noncritical congruence classes. -/
theorem f_other_returns (x : Nat) (hx : 0<x) (hn : x%3≠1) :
    ∃ t k j r l, 0<t ∧ r≤1 ∧ (l=blank ∨ l=markTail) ∧
      run t (fEdge x) =
        some (A0 (pre [true,true] (P k (Ones j l))) (cons true (Z r blank))) := by
  have h : (∃ n, x=6*n+2) ∨ (∃ n, x=6*n+3) ∨
      (∃ n, x=6*n+5) ∨ (∃ n, x=6*n+6) := by
    have hh : x%6=2 ∨ x%6=3 ∨ x%6=5 ∨ x%6=0 := by omega
    rcases hh with h|h|h|h
    · exact Or.inl ⟨x/6, by omega⟩
    · exact Or.inr (Or.inl ⟨x/6, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x/6, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x/6-1, by omega⟩))
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩
  · refine ⟨_,18*n+12,12*n+4,0,blank,?_,by omega,Or.inl rfl,f_mod6_two n⟩
    unfold fLeftTwo
    omega
  · let a := (13*n+6)/2
    let r := (13*n+6)%2
    refine ⟨_,3*a+3,9*n+2,r,markTail,?_,?_,Or.inr rfl,
      f_mod6_three n a r (by dsimp [a,r]; omega)⟩
    · unfold fLeftZero; omega
    · dsimp [r]; omega
  · let a := (13*n+11)/2
    let r := (13*n+11)%2
    refine ⟨_,3*a+3,9*n+6,r,blank,?_,?_,Or.inl rfl,
      f_mod6_five n a r (by dsimp [a,r]; omega)⟩
    · unfold fLeftTwo; omega
    · dsimp [r]; omega
  · refine ⟨_,24*n+28,0,0,markTail,?_,by omega,Or.inr rfl,f_mod6_zero n⟩
    unfold fLeftZero; omega

theorem lift_f_other_returns {c : BB6Coverage.Config} (x : Nat)
    (hx : 0<x) (hn : x%3≠1) (hc : relative c = fEdge x) :
    ∃ t k j r l e, 0<t ∧ r≤1 ∧ (l=blank ∨ l=markTail) ∧
      BB6Coverage.run table t c = some e ∧
      relative e = A0 (pre [true,true] (P k (Ones j l))) (cons true (Z r blank)) := by
  obtain ⟨t,k,j,r,l,ht,hr,hl,h⟩ := f_other_returns x hx hn
  have h' : run t (relative c) = some (A0 (pre [true,true] (P k (Ones j l))) (cons true (Z r blank))) := by
    rw [hc]; exact h
  obtain ⟨e,he,hr'⟩ := lift_run h'
  exact ⟨t,k,j,r,l,e,ht,hr,hl,he,hr'⟩

#print axioms f_other_returns
#print axioms lift_f_other_returns
end H215
