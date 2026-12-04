import H215Section
namespace H215

theorem two_left_align (k : Nat) (l : Tape) :
  V (k+1) (cons false l) = cons true (P k (ZZ l)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cons true (cons false (V (k+1) (cons false l))) =
      cons true (cons false (cons true (P k (ZZ l))))
    rw [ih]

/-- Two remaining unary cells reduce the alternating exponent by one.
    This is not a three-cell drain: the zero following the two cells matters. -/
theorem remainder_two_to_defect (k : Nat) (l r : Tape) :
  run (6*(k+1)+9) (B1 (P (k+1) (pre [true,true,false] l)) (K r)) =
    some (B1 (P k (ZZ l)) (K (Z 1 r))) := by
  have h₁ := b_sweep (k+1) (pre [true,true,false] l) (K r)
  have h₂ := b_to_c (cons false l) (V (k+1) (K r))
  have h₃ := c_sweep (k+1) (cons false l) (pre [false,false,true,false,true] r)
  rw [drain_align] at h₂
  rw [two_left_align] at h₃
  have h₄ := c_back (P k (ZZ l)) (Z 1 r)
  have h := chain (chain (chain h₁ h₂) h₃) h₄
  have ht : 2*(k+1)+2+4*(k+1)+7 = 6*(k+1)+9 := by omega
  rw [ht] at h
  exact h

theorem even_defect_from_b (n b : Nat) (l : Tape) :
  run ((2*n+4)*(6*(2*n+4)+15)+21+14*(n+2+b))
    (B1 (P (4*n+8) (ZZ l)) (K (Z (2*b) blank))) =
    some (A0 (pre [true,true] (P (3*(n+2+b)+3) (Ones (2*n+1) l))) (cons true blank)) := by
  let j := 2*n+4
  have h₂ := defect_drain_iter 0 j l (Z (2*b) blank)
  have hk : 0+2*j = 4*n+8 := by dsimp [j]; omega
  rw [hk] at h₂
  have hc : 6*0+6*j+15 = 6*j+15 := by omega
  rw [hc] at h₂
  change run (j*(6*j+15)) (B1 (P (4*n+8) (ZZ l)) (K (Z (2*b) blank))) =
    some (B1 (ZZ (Ones j l)) (K (Z j (Z (2*b) blank)))) at h₂
  have h₃ := even_finish (Ones (2*n+1) l) (Z j (Z (2*b) blank))
  have he : J 1 (Ones (2*n+1) l) = Ones j l := by
    rw [j_ones]
    change rep [true] (3*1) (rep [true] (2*n+1) l) = rep [true] j l
    rw [rep_add]
    congr 1
    dsimp [j]
    omega
  rw [he] at h₃
  have hj : Z j (Z (2*b) blank) = Z (2*(n+2+b)) blank := by
    rw [Z,rep_add]
    congr 1
    dsimp [j]
    omega
  have h₃' : run 21 (B1 (ZZ (Ones j l)) (K (Z j (Z (2*b) blank)))) =
      some (A0 (pre [true,true] (P 3 (Ones (2*n+1) l))) (S (n+2+b) (cons true blank))) := by
    rw [hj,z_align] at h₃
    rw [hj]
    exact h₃
  have h₄ := a_sweep 3 (n+2+b) (Ones (2*n+1) l) (cons true blank)
  have hf : 3+3*(n+2+b) = 3*(n+2+b)+3 := by omega
  rw [hf] at h₄
  exact chain (chain h₂ h₃') h₄

/-- Two-parameter section step: all lengths vary independently. -/
theorem even_unary_return (n b : Nat) (l : Tape) :
  run (10+(6*(4*n+8)+9)*(2*b)+(2*n+4)*(6*(2*n+4)+15)+21+14*(n+2+b))
    (A0 (pre [true,true] (P (4*n+8) (J (2*b) (ZZ l)))) (cons true blank)) =
    some (A0 (pre [true,true] (P (3*(n+2+b)+3) (Ones (2*n+1) l))) (cons true blank)) := by
  have h₁ := edge_drain (4*n+8) (2*b) (ZZ l)
  have h₂ := even_defect_from_b n b l
  have h := chain h₁ h₂
  have ht : 10+(6*(4*n+8)+9)*(2*b)+((2*n+4)*(6*(2*n+4)+15)+21+14*(n+2+b)) =
    10+(6*(4*n+8)+9)*(2*b)+(2*n+4)*(6*(2*n+4)+15)+21+14*(n+2+b) := by omega
  rw [ht] at h
  exact h

theorem remainder_two_return (n b : Nat) (l : Tape) :
  run (10+(6*(4*n+9)+9)*(2*b+1)+(6*(4*n+9)+9)+
      ((2*n+4)*(6*(2*n+4)+15)+21+14*(n+3+b)))
    (A0 (pre [true,true] (P (4*n+9) (J (2*b+1) (pre [true,true,false] l)))) (cons true blank)) =
    some (A0 (pre [true,true] (P (3*(n+3+b)+3) (Ones (2*n+1) l))) (cons true blank)) := by
  have h₁ := edge_drain (4*n+9) (2*b+1) (pre [true,true,false] l)
  have h₂ := remainder_two_to_defect (4*n+8) l (Z (2*b+1) blank)
  have hk : 4*n+8+1 = 4*n+9 := by omega
  rw [hk] at h₂
  have hz : Z 1 (Z (2*b+1) blank) = Z (2*(b+1)) blank := by
    rw [Z,rep_add]; congr 1; omega
  rw [hz] at h₂
  have h₃ := even_defect_from_b n (b+1) l
  have he : n+2+(b+1) = n+3+b := by omega
  rw [he] at h₃
  exact chain (chain h₁ h₂) h₃

#print axioms remainder_two_return
#print axioms remainder_two_to_defect
#print axioms even_unary_return
end H215
