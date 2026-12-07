import Lean
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget

/-- If the high and low terms are separated by a common radix boundary,
a residue equality for a near-power modulus has only two possibilities.
The assumptions deliberately allow arbitrary radix powers, not just 2. -/
theorem separated_modulus {Y D a K X J L B : Nat}
    (hY : Y=D+a) (hD : 0<D) (hX : X≤D)
    (hBD : B≤D) (hJ : J<D)
    (hsmall : K*B+J<D) (hlow : J+a*K<B) (hL : L<B)
    (hBY : B∣Y) (hcase : X≤B ∨ B∣X)
    (hmod : (K*X+J)%D=L%D) :
    K*X+J=L ∨ ∃ v, K*X=Y*v ∧ J+a*v=L := by
  have hL' := Nat.lt_of_lt_of_le hL hBD
  rw [Nat.mod_eq_of_lt hL'] at hmod
  rcases hcase with hx|hx
  · have hh := Nat.mul_le_mul_left K hx
    rw [Nat.mod_eq_of_lt (by omega : K*X+J<D)] at hmod
    exact Or.inl hmod
  · let v := (K*X+J)/D
    have he : K*X+J=L+D*v := by
      have hh := Nat.mod_add_div (K*X+J) D
      rw [hmod] at hh
      exact hh.symm
    have hv : v≤K := by
      by_cases hh : v≤K
      · exact hh
      exfalso
      have h := Nat.mul_le_mul_left D (show K+1≤v by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm D K] at h
      have hh' := Nat.mul_le_mul_left K hX
      omega
    have hh := congrArg (fun x : Nat => x*v) hY
    rw [Nat.add_mul] at hh
    have he' : K*X+(J+a*v)=L+Y*v := by omega
    have hlow' : J+a*v<B := by
      have hh := Nat.mul_le_mul_left a hv
      omega
    have h1 : (K*X)%B=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hx K)
    have h2 : (Y*v)%B=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hBY v)
    have hemod := congrArg (fun x : Nat => x%B) he'
    rw [Nat.add_mod (K*X),h1,Nat.zero_add,Nat.mod_mod,
      Nat.add_mod L (Y*v),h2,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt hlow',Nat.mod_eq_of_lt hL] at hemod
    exact Or.inr ⟨v,by omega,hemod⟩

/-- Exact reduction of a large exponent modulo a near-power modulus. -/
theorem near_power_reduce {m q a D : Nat}
    (hY : 2^q=D+a) :
    2^m%D=(2^(m%q)*a^(m/q))%D := by
  have hmod : 2^q%D=a%D := by rw [hY,Nat.add_mod_left]
  have hsplit : 2^m=2^(m%q)*(2^q)^(m/q) := by
    rw [←Nat.pow_mul,←Nat.pow_add,Nat.mod_add_div]
  rw [hsplit,Nat.mul_mod (2^(m%q)) ((2^q)^(m/q)) D,
      Nat.pow_mod (2^q) (m/q) D,hmod,←Nat.pow_mod,←Nat.mul_mod]

#print axioms separated_modulus
#print axioms near_power_reduce

end BB6.Agent2F321AlternatingBudget
