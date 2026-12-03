import ChampionScoreWindow
namespace BB6.Agent10.ChampionWindow
open BB6ChampionArithmetic

private theorem pow_even_offset (m : Nat) : 2^(2*m+3)%12=8 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+3=(2*m+3)+2 by omega,Nat.pow_add,Nat.mul_mod,ih]

theorem nextRight_mod12 (a : Nat) (ha : 3≤a) (ho : a%2=1) : nextRight a%12=7 := by
  have he : a=2*((a-3)/2)+3 := by omega
  have h := pow_even_offset ((a-3)/2)
  rw [← he] at h
  unfold nextRight
  have hp := Nat.one_le_pow a 2 (by decide)
  omega

theorem rightAfter_mod12 (n b : Nat) (hb : b%12=7) : rightAfter n b%12=7 := by
  induction n generalizing b with
  | zero => exact hb
  | succ n ih => exact ih _ (nextRight_mod12 b (by omega) (by omega))

theorem boundary_residues (A B : Nat) (ha : A%12=7) (hB : B=nextRight A) :
    B%12=7 ∧ (B-(A+4)/2)%6=2 := by
  have hb := nextRight_mod12 A (by omega) (by omega)
  rw [← hB] at hb
  have hpow := Nat.one_le_pow A 2 (by decide)
  have hlin := BB6.Agent10.PrimitiveClock.pow_linear A
  unfold nextRight at hB
  exact ⟨hb,by omega⟩

#print axioms boundary_residues
end BB6.Agent10.ChampionWindow
