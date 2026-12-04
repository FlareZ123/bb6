import H215Macro
namespace H215

def pureEdge (k : Nat) : Config :=
  A0 (pre [true,true] (P k blank)) (cons true blank)
def markedEdge (k : Nat) : Config :=
  A0 (pre [true,true] (P k (pre [false,false,true] blank))) (cons true blank)

theorem residue_one (l r : Tape) :
  run 16 (B1 (P 1 (ZZ l)) (K r)) =
    some (C0 (pre [true,true] l) (Z 2 r)) := rfl

theorem final_one (r : Tape) :
  run 22 (C0 (cons true blank) (Z 1 r)) =
    some (A0 (pre [true,true] (P 1 (pre [false,false,true] blank))) (cons true r)) := by
  rfl

theorem z_align (m : Nat) (r : Tape) :
  cons true (Z (2*m) r) = S m (cons true r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    have h := rep_add [true,false,true] 2 (2*m) r
    rw [Nat.add_comm 2 (2*m)] at h
    change Z 2 (Z (2*m) r) = Z (2*m+2) r at h
    rw [← h]
    change pre [true,true,false,true,true,false] (cons true (Z (2*m) r)) =
      pre [true,true,false,true,true,false] (S m (cons true r))
    rw [ih]

theorem j_ones (n : Nat) (r : Tape) : J n r = Ones (3*n) r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change pre [true,true,true] (J n r) = pre [true,true,true] (Ones (3*n) r)
    rw [ih]

theorem pure_residue_five (n : Nat) :
  run ((3*n+2)*(6*(3*n+2)+21)+37*n+85) (pureEdge (6*n+5)) =
    some (markedEdge (6*n+7)) := by
  let j := 3*n+2
  have hz : ZZ blank = blank := by funext x; cases x with | zero => rfl | succ x => cases x <;> rfl
  have h₁ := entry (P (6*n+5) blank)
  have h₂ := defect_drain_iter 1 j blank blank
  rw [hz] at h₂
  have hk : 1+2*j = 6*n+5 := by dsimp [j]; omega
  rw [hk] at h₂
  have hc : 6*1+6*j+15 = 6*j+21 := by omega
  rw [hc] at h₂
  have h₃ := residue_one (Ones j blank) (Z j blank)
  have hleft : pre [true,true] (Ones j blank) = J (n+1) (cons true blank) := by
    rw [j_ones]
    change Ones (j+2) blank = Ones (3*(n+1)) (Ones 1 blank)
    change rep [true] (j+2) blank = rep [true] (3*(n+1)) (rep [true] 1 blank)
    rw [rep_add]
    congr 1
  have hright : Z 2 (Z j blank) = Z (j+2) blank := by
    rw [Z, rep_add]; congr 1; omega
  rw [hleft,hright] at h₃
  have h₄ := c0_drain_iter 0 (n+1) (cons true blank) (Z (j+2) blank)
  change run ((6*0+9)*(n+1)) (C0 (J (n+1) (cons true blank)) (Z (j+2) blank)) =
    some (C0 (cons true blank) (Z (n+1) (Z (j+2) blank))) at h₄
  have hr : Z (n+1) (Z (j+2) blank) = Z (4*n+5) blank := by
    rw [Z,rep_add]; congr 1; dsimp [j]; omega
  rw [hr] at h₄
  have h₅ := final_one (Z (2*(2*n+2)) blank)
  have he : Z 1 (Z (2*(2*n+2)) blank) = Z (4*n+5) blank := by
    rw [Z,rep_add]; congr 1; omega
  rw [he,z_align] at h₅
  have h₆ := a_sweep 1 (2*n+2) (pre [false,false,true] blank) (cons true blank)
  have hf : 1+3*(2*n+2) = 6*n+7 := by omega
  rw [hf] at h₆
  have h := chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆
  have ht : 10+j*(6*j+21)+16+(6*0+9)*(n+1)+22+14*(2*n+2) =
    (3*n+2)*(6*(3*n+2)+21)+37*n+85 := by dsimp [j]; omega
  rw [ht] at h
  exact h

theorem final_zero (r : Tape) :
  run 24 (C0 blank (Z 1 r)) =
    some (A0 (pre [true,true] (P 1 (pre [false,false,true] blank))) (cons true r)) := rfl

theorem marked_residue_one (n : Nat) :
  run ((3*n)*(6*(3*n)+21)+37*n+73) (markedEdge (6*n+1)) =
    some (markedEdge (6*n+4)) := by
  let j := 3*n
  have h₁ := entry (P (6*n+1) (ZZ (cons true blank)))
  have h₂ := defect_drain_iter 1 j (cons true blank) blank
  have hk : 1+2*j = 6*n+1 := by dsimp [j]; omega
  rw [hk] at h₂
  have hc : 6*1+6*j+15 = 6*j+21 := by omega
  rw [hc] at h₂
  have h₃ := residue_one (Ones j (cons true blank)) (Z j blank)
  have hleft : pre [true,true] (Ones j (cons true blank)) = J (n+1) blank := by
    rw [j_ones]
    change rep [true] (j+2) (rep [true] 1 blank) = rep [true] (3*(n+1)) blank
    rw [rep_add]
    congr 1
  have hright : Z 2 (Z j blank) = Z (j+2) blank := by
    rw [Z, rep_add]; congr 1; omega
  rw [hleft,hright] at h₃
  have h₄ := c0_drain_iter 0 (n+1) blank (Z (j+2) blank)
  change run ((6*0+9)*(n+1)) (C0 (J (n+1) blank) (Z (j+2) blank)) =
    some (C0 blank (Z (n+1) (Z (j+2) blank))) at h₄
  have hr : Z (n+1) (Z (j+2) blank) = Z (4*n+3) blank := by
    rw [Z,rep_add]; congr 1; dsimp [j]; omega
  rw [hr] at h₄
  have h₅ := final_zero (Z (2*(2*n+1)) blank)
  have he : Z 1 (Z (2*(2*n+1)) blank) = Z (4*n+3) blank := by
    rw [Z,rep_add]; congr 1; omega
  rw [he,z_align] at h₅
  have h₆ := a_sweep 1 (2*n+1) (pre [false,false,true] blank) (cons true blank)
  have hf : 1+3*(2*n+1) = 6*n+4 := by omega
  rw [hf] at h₆
  have h := chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆
  have ht : 10+j*(6*j+21)+16+(6*0+9)*(n+1)+24+14*(2*n+1) =
    (3*n)*(6*(3*n)+21)+37*n+73 := by dsimp [j]; omega
  rw [ht] at h
  exact h

theorem even_finish (l r : Tape) :
  run 21 (B1 (ZZ (J 1 l)) (K r)) =
    some (A0 (pre [true,true] (P 3 l)) (cons true r)) := rfl

/-- Arbitrary-tail return on every sufficiently long even alternating block.
    The untouched tail l is not required to be blank or finite. -/
theorem even_return (n : Nat) (l : Tape) :
  run ((2*n+4)*(6*(2*n+4)+15)+14*n+59)
    (A0 (pre [true,true] (P (4*n+8) (ZZ l))) (cons true blank)) =
    some (A0 (pre [true,true] (P (3*n+9) (Ones (2*n+1) l))) (cons true blank)) := by
  let j := 2*n+4
  have h₁ := entry (P (4*n+8) (ZZ l))
  have h₂ := defect_drain_iter 0 j l blank
  have hk : 0+2*j = 4*n+8 := by dsimp [j]; omega
  rw [hk] at h₂
  have hc : 6*0+6*j+15 = 6*j+15 := by omega
  rw [hc] at h₂
  change run (j*(6*j+15)) (B1 (P (4*n+8) (ZZ l)) (K blank)) =
    some (B1 (ZZ (Ones j l)) (K (Z j blank))) at h₂
  have h₃ := even_finish (Ones (2*n+1) l) (Z j blank)
  have he : J 1 (Ones (2*n+1) l) = Ones j l := by
    rw [j_ones]
    change rep [true] (3*1) (rep [true] (2*n+1) l) = rep [true] j l
    rw [rep_add]
    congr 1
    dsimp [j]
    omega
  rw [he] at h₃
  have hj : j = 2*(n+2) := by dsimp [j]; omega
  rw [hj,z_align] at h₃
  rw [hj] at h₂
  have h₄ := a_sweep 3 (n+2) (Ones (2*n+1) l) (cons true blank)
  have hf : 3+3*(n+2) = 3*n+9 := by omega
  rw [hf] at h₄
  have h := chain (chain (chain h₁ h₂) h₃) h₄
  have ht : 10+2*(n+2)*(6*(2*(n+2))+15)+21+14*(n+2) =
    (2*n+4)*(6*(2*n+4)+15)+14*n+59 := by
      have hh : 2*(n+2)=2*n+4 := by omega
      rw [hh]
      omega
  rw [ht] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem blank_seed : run 104 (A0 blank blank) = some (markedEdge 4) := by
  rfl

#print axioms even_return
#print axioms blank_seed
#print axioms marked_residue_one
#print axioms pure_residue_five
end H215
