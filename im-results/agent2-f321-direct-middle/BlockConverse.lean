import WordRosterSource
namespace BB6.Agent2F321LongTail
open BB6.Agent2F321WordAffine
open BB6.Agent31F321ArbitraryFar

private theorem two_pow_succ_lower (h : Nat) : h+1≤2^h := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ]; omega

theorem highBlock_of_balance {h z c a d : Nat}
    (hRank : a+d=z+c+h) (hV : d+3=2^h*(c+3)) :
    HighBlock h z c a d := by
  induction h generalizing z c a d with
  | zero =>
    simp at hV
    have hc : d=c := by omega
    have hz : a=z := by omega
    subst d
    subst a
    exact .nil z c
  | succ h ih =>
    have hh := two_pow_succ_lower h
    rw [Nat.pow_succ] at hV
    have hp := Nat.mul_le_mul_right (c+3) hh
    have hp' : (h+1)*3≤(h+1)*(c+3) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hp hp'
    have hV' : d+3=2^h*(2*c+6) := by
      rw [hV, Nat.mul_assoc]
      congr 1 <;> omega
    have hlow := Nat.mul_le_mul_right (2*c+6) hh
    have hl := Nat.mul_le_mul_left h (show 6≤2*c+6 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hlow
    have hg : c+2≤z := by omega
    apply HighBlock.cons hg
    apply ih
    · omega
    · omega

private theorem four_pow_lower (r : Nat) : 1+3*r≤4^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

theorem farBlock_of_balance {r a d A D : Nat}
    (hRank : A+D=a+d+6*r) (hU : A+2=4^r*(a+2)) (hD : 3≤D)
    (hLast : 0<r → A+2≤a+d+5+6*(r-1)) :
    Guarded (List.replicate r .far) a d A D := by
  induction r generalizing a d A D with
  | zero =>
    simp at hU
    have hA : A=a := by omega
    have hD' : D=d := by omega
    subst A
    subst D
    exact .nil a d
  | succ r ih =>
    have hp := four_pow_lower r
    rw [Nat.pow_succ] at hU
    have hp' := Nat.mul_le_mul_right (a+2) hp
    rw [Nat.add_mul, Nat.one_mul] at hp'
    have hmul : 6*r≤(3*r)*(a+2)*4 := by
      have h := Nat.mul_le_mul_left (3*r) (show 2≤a+2 by omega)
      omega
    have hLast' : A+2≤a+d+5+6*r := by
      simpa using hLast (by omega)
    have hU' : A+2=4^r*(4*a+8) := by
      rw [hU, Nat.mul_assoc]
      congr 1 <;> omega
    have hg : 3*a+3≤d := by
      have hh := Nat.mul_le_mul_right 4 hp'
      have hU'' : A+2=(4^r*(a+2))*4 := by
        rw [hU', Nat.mul_assoc]
        congr 1 <;> omega
      omega
    rw [List.replicate_succ]
    apply Guarded.far hg
    apply ih
    · omega
    · omega
    · exact hD
    · intro hr
      have hsub : r-1+1=r := by omega
      omega
#print axioms highBlock_of_balance
#print axioms farBlock_of_balance
end BB6.Agent2F321LongTail
