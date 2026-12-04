import H215TerminalOne
namespace H215

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
theorem last_marker22 (l w : Tape) :
    run 22 (A0 (pre [true,true] l) (cons true (Z 1 (K (Z 1 w))))) =
    some (A0 (pre [true,true] (P 5 l)) (cons true w)) := by
  rfl

attribute [local irreducible] run

/-- The last single alternating pair of the nested right corridor, with
    arbitrary untouched right suffix. -/
theorem inner_last (i : Nat) (w : Tape) :
    run (90*i*i+388*i+538) (inner i 1 w) =
    some (A0 (pre [true,true] (P (6*i+12) (J (i+1) (cons true blank))))
      (cons true (Z 1 w))) := by
  let k := 6*i+9
  let b := 6*i+7
  let j := 3*i+5
  let l := cons true blank
  have h₁ := inner_entry10 (P k (J i l)) w
  have h₂ := drain_iter k i l w
  have h₃ := b_sweep k l (K (Z i w))
  have h₄ := inner_mark26 (V (b+1) (K (Z i w)))
  rw [Vadd,show 1+(b+1)=k by dsimp [b,k] <;> omega] at h₄
  have h₅ := marked_corridor_core b (Z i w)
  rw [show b+2=k by dsimp [b,k] <;> omega,show b+3=2*j by dsimp [b,j] <;> omega] at h₅
  have hz : Z 2 (Z i w) = Z (i+2) w := by
    simp only [Z,rep_add]; congr 1 <;> omega
  rw [hz] at h₅
  have h₆ := defect_drain_iter 0 j (Ones 2 blank) (Z (i+2) w)
  simp only [Nat.zero_add,Nat.mul_zero] at h₆
  have hp0 (v : Tape) : P 0 v = v := rfl
  rw [hp0] at h₆
  have hl : Ones j (Ones 2 blank) = J 1 (J (i+1) l) := by
    rw [j_ones,j_ones]
    change Ones j (Ones 2 blank) = Ones 3 (Ones (3*(i+1)) (Ones 1 blank))
    simp only [Ones,rep_add]
    congr 1
    dsimp [j]; omega
  have hr : Z j (Z (i+2) w) = Z (2*(2*i+3)) (Z 1 w) := by
    simp only [Z,rep_add]; congr 1; dsimp [j]; omega
  rw [hl,hr] at h₆
  have h₇ := even_finish (J (i+1) l) (Z (2*(2*i+3)) (Z 1 w))
  rw [z_align] at h₇
  have h₈ := a_sweep 3 (2*i+3) (J (i+1) l) (cons true (Z 1 w))
  rw [show 3+3*(2*i+3)=6*i+12 by omega] at h₈
  have h := chain (chain (chain (chain (chain (chain (chain h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈
  have ht : 10+(6*k+9)*i+2*k+26+(10*b+126)+j*(6*j+15)+21+14*(2*i+3) =
      90*i*i+388*i+538 := by
    dsimp [k,b,j]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    have hm (c : Nat) : i*(i*c) = c*(i*i) := by ac_rfl
    simp only [hm]
    omega
  rw [ht] at h
  exact h

/-- All positive even m in F(3m+1) have a counted nested exit to a
    single alternating/unary block with exactly one right triple. -/
theorem critical_even_m_return (n : Nat) :
    run (criticalPrefixCost (2*(n+1))+innerTotal (9*(n+1))+
      (90*(9*(n+1))*(9*(n+1))+388*(9*(n+1))+538)+22+14*(2*n+1))
      (critical (2*(n+1))) =
    some (A0 (pre [true,true] (P (60*(n+1)+14) (J (9*(n+1)+1) (cons true blank))))
      (cons true (Z 1 blank))) := by
  let i := 9*(n+1)
  let l := P (6*i+12) (J (i+1) (cons true blank))
  have h₁ := critical_nested (2*(n+1)) i 1 (by dsimp [i]; omega)
  have he : 2*(2*(n+1))=4*n+4 := by omega
  rw [he] at h₁
  have h₂ := inner_last i (K (Z (4*n+4) blank))
  have hz : Z 1 (Z (2*(2*n+1)) (Z 1 blank)) = Z (4*n+4) blank := by
    simp only [Z,rep_add]; congr 1; omega
  have h₃ := last_marker22 l (Z (2*(2*n+1)) (Z 1 blank))
  dsimp [l] at h₃
  rw [hz,Padd,z_align] at h₃
  have h₄ := a_sweep (5+(6*i+12)) (2*n+1) (J (i+1) (cons true blank)) (cons true (Z 1 blank))
  have hk : 5+(6*i+12)+3*(2*n+1)=60*(n+1)+14 := by dsimp [i]; omega
  rw [hk] at h₄
  have h := chain (chain (chain h₁ h₂) h₃) h₄
  exact h

#print axioms inner_last
#print axioms last_marker22
#print axioms critical_even_m_return
end H215
