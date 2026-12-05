import FastDrain

namespace H023.Frontier

/-- A lower bound sufficient to certify every earlier reset, not just
the final residual inequality. -/
theorem pow_three_succ_le (s : Nat) : s+1≤3^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ]; omega

/-- Exact shape and reset count of the odd counter drain at a given
level, from an arbitrary initial p=1 and r=a-1. The equality is
subtraction-free so no truncated subtraction can produce a spurious
reset level. The clock stays in fastDrain.moves. -/
theorem fastDrain_shape_level (J a s j : Nat)
    (ha : 1≤a) (hj : j+a*3^s=J+a+s)
    (hstop : j<2*(a*3^s-1)) :
    let o := fastDrain J 1 (a-1)
    o.resets=s ∧ o.padded=decide (j%2=0) ∧
    o.pairs=(if j%2=0 then 3*(j/2)+2 else 3*(j/2)+4) ∧
    o.ones=2*(a*3^s-1-j/2)-1 := by
  induction s generalizing J a j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.add_zero] at hj hstop
    have he : J=j := by omega
    subst J
    rw [fastDrain]
    simp only [dif_neg (show ¬2*(a-1)<j by omega),
      if_neg (show j≠2*(a-1) by omega)]
    by_cases h : j%2=0
    · simp [h]; omega
    · simp [h]; omega
  | succ s ih =>
    have hpow : a*3^(s+1)=(3*a)*3^s := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow] at hj hstop
    have hmul := Nat.mul_le_mul_left (3*a) (pow_three_succ_le s)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    have hsl : s≤3*a*s := by
      calc
        s = 1*s := by simp
        _ ≤ 3*a*s := Nat.mul_le_mul_right s (by omega)
    have hgo : 2*(a-1)<J := by omega
    let J' := J-2*(a-1)-1
    let a' := 3*a
    have hnew : 1+3*(a-1)+1=a'-1 := by dsimp [a']; omega
    have hj' : j+a'*3^s=J'+a'+s := by dsimp [a',J']; omega
    have hres := ih J' a' j (by dsimp [a']; omega) hj' hstop
    dsimp only at hres ⊢
    rw [fastDrain,dif_pos hgo]
    simp only [hnew,hpow]
    rcases hres with ⟨h0,h1,h2,h3⟩
    dsimp [J',a'] at h0 h1 h2 h3
    exact ⟨congrArg (fun x : Nat => x+1) h0,h1,h2,h3⟩

theorem fastDrain_distinguished_level (J s j : Nat)
    (hj : j+3^(s+1)=J+3+s) (hstop : j<2*(3^(s+1)-1)) :
    let o := fastDrain J 1 2
    o.resets=s ∧ o.padded=decide (j%2=0) ∧
    o.pairs=(if j%2=0 then 3*(j/2)+2 else 3*(j/2)+4) ∧
    o.ones=2*(3^(s+1)-1-j/2)-1 := by
  have he : 3*3^s=3^(s+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  simpa only [he] using fastDrain_shape_level J 3 s j (by decide)
    (by simpa only [he] using hj) (by simpa only [he] using hstop)

#print axioms fastDrain_shape_level
#print axioms fastDrain_distinguished_level
end H023.Frontier
