import OddStreakBudget

namespace Agent7EvenParentFatal

private theorem pow5_step (q : Nat) (hq : 64≤q) :
    (2*q+5)^5≤2*(2*q+3)^5 := by
  have hlin : 131*(2*q+5)≤133*(2*q+3) := by omega
  have hp := Nat.pow_le_pow_left hlin 5
  rw [Nat.mul_pow,Nat.mul_pow] at hp
  rw [show (131:Nat)^5=38579489651 by decide,show (133:Nat)^5=41615795893 by decide] at hp
  omega

private theorem pow5_gap_aux (n : Nat) : 16*(2*(n+64)+3)^5 < 2^(n+64) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs := pow5_step (n+64) (by omega)
    rw [show n+1+64=n+64+1 by omega,
      show 2*(n+64+1)+3=2*(n+64)+5 by omega,
      Nat.pow_succ 2 (n+64)]
    omega

theorem half_power_gap (J : Nat) (hJ : 128≤J) :
    16*(J+2)^5<2^(J/2) := by
  let q := J/2
  have hq : 64≤q := by dsimp [q]; omega
  have h := pow5_gap_aux (q-64)
  rw [show q-64+64=q by omega] at h
  have hle : J+2≤2*q+3 := by dsimp [q]; omega
  have hp := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hle 5)
  exact Nat.lt_of_le_of_lt hp h

/-- A half-level budget is insufficient whenever the terminal level is at
most twice the last even-entry level. This is a pure integer consequence of
both fatal-tail inequalities, with no logarithmic approximation. -/
theorem fatal_budget_linear (J L W E : Nat) (hJ : 128≤J)
    (hL : L≤2*J) (hW : W≤2^E)
    (hf : 2^J≤(J+2)^2*(W*((max (3*(J+2)^2) (6*(2*L+5))+(2*L+5))*(2*L+6)))) :
    J<2*E := by
  by_cases he : J<2*E
  · exact he
  · exfalso
    let N := J+2
    have hN : 130≤N := by dsimp [N]; omega
    have hs : N^2=N*N := by rw [Nat.pow_succ,Nat.pow_one]
    have hmul := Nat.mul_le_mul_right N (show 130≤N by omega)
    have hsq : 130*N≤N^2 := by rw [hs]; exact hmul
    have hv : 2*L+5≤4*N := by dsimp [N]; omega
    have hv' : 2*L+6≤4*N := by dsimp [N]; omega
    have h6 : 6*(2*L+5)≤3*N^2 := by omega
    have hvSq : 2*L+5≤N^2 := by omega
    have hmax : max (3*N^2) (6*(2*L+5))=3*N^2 := Nat.max_eq_left h6
    have hfactor : (max (3*N^2) (6*(2*L+5))+(2*L+5))*(2*L+6)≤16*N^3 := by
      rw [hmax]
      have h1 : 3*N^2+(2*L+5)≤4*N^2 := by omega
      have hh := Nat.mul_le_mul h1 hv'
      have hh' : (4*N^2)*(4*N)=16*N^3 := by
        rw [show N^3=N^2*N by rw [Nat.pow_succ],show (16:Nat)=4*4 by decide]
        ac_rfl
      rw [hh'] at hh
      exact hh
    have hE : E≤J/2 := by omega
    have hW2 : W≤2^(J/2) := Nat.le_trans hW
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).2 hE)
    have hgap := half_power_gap J hJ
    change 16*N^5<2^(J/2) at hgap
    have hh := Nat.mul_le_mul_left (N^2) (Nat.mul_le_mul hW2 hfactor)
    have hp : N^2*(2^(J/2)*(16*N^3))=2^(J/2)*(16*N^5) := by
      rw [show N^5=N^2*N^3 by rw [←Nat.pow_add]]
      ac_rfl
    rw [hp] at hh
    change 2^J≤N^2*(W*((max (3*N^2) (6*(2*L+5))+(2*L+5))*(2*L+6))) at hf
    have hlt := Nat.mul_lt_mul_of_pos_left hgap (Nat.pow_pos (by decide : 0<2) : 0<2^(J/2))
    rw [←Nat.pow_add] at hlt
    have hp' : 2^(J/2+J/2)≤2^J := (Nat.pow_le_pow_iff_right (by decide : 1<2)).2 (by omega)
    omega

#print axioms half_power_gap
#print axioms fatal_budget_linear
end Agent7EvenParentFatal
