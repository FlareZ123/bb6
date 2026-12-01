import Lean
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
namespace BB6.Agent46DeepCancellationReset

theorem denominator_size_step (S L m : Nat) (h : 2^S≤L) :
    2^(S+m)≤L*(2^m+3) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h (by omega)

theorem cancellation_dominates_den (L m k : Nat) (d : Int)
    (hL : 0<L) (hm : 4≤m) (hd : d<2*(L:Int))
    (hc : (3:Int)^k=2*(L:Int)*m-d-5*L) :
    L<3^k := by
  have hmI : (4:Int)≤(m:Int) := by omega
  have hL0 : 0≤2*(L:Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hmI hL0
  have hh : (L:Int)<(3:Int)^k := by omega
  exact_mod_cast hh

/-- After the history weight has crossed the quadratic barrier, exact
cancellation indices are smaller than the accumulated weight. -/
theorem late_cancel_small (n S L m k : Nat)
    (hL : 2^S≤L) (hc : L<3^k) (hn : 2*n≤S*S)
    (hm : 0<m) (hk : 0<k) (he : n=k*m) : m<S := by
  have h3 : 3^k≤2^(2*k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide : (3:Nat)≤2^2) k
  have hs : S<2*k := by
    by_cases h : S<2*k
    · exact h
    · have hh : 2^(2*k)≤2^S := Nat.pow_le_pow_right (by decide : (0:Nat)<2) (by omega)
      omega
  have hnpos : 0<n := by rw [he]; exact Nat.mul_pos hk hm
  have hS : 0<S := by
    by_cases h : 0<S
    · exact h
    · have hz : S=0 := by omega
      rw [hz] at hn
      omega
  by_cases h : m<S
  · exact h
  · have hms : S≤m := by omega
    have h1 := Nat.mul_le_mul_left k hms
    have h2 := Nat.mul_lt_mul_of_pos_right hs hS
    have h3 : 2*k*S≤2*n := by rw [he,Nat.mul_assoc]; omega
    omega

theorem late_cancel_inside_bit_bound (n S L m k H : Nat)
    (hL : 2^S≤L) (hc : L<3^k) (hn : 2*n≤S*S)
    (hm : 0<m) (hk : 0<k) (he : n=k*m)
    (hH : 3^k<2^H) : m<H := by
  have hsmall := late_cancel_small n S L m k hL hc hn hm hk he
  have hs : S<H := by
    by_cases h : S<H
    · exact h
    · have hh : 2^H≤2^S := Nat.pow_le_pow_right (by decide : (0:Nat)<2) (by omega)
      omega
  omega

/-- A large cancellation establishes the barrier. -/
theorem cancellation_reset (n S m k : Nat) (he : n=k*m)
    (hlarge : 2*(k+1)≤m) : 2*(n+m)≤(S+m)*(S+m) := by
  calc
    2*(n+m)=2*(k+1)*m := by rw [he]; grind
    _≤m*m := Nat.mul_le_mul_right m hlarge
    _≤(S+m)*(S+m) := Nat.mul_le_mul (by omega) (by omega)

/-- Every ordinary or exceptional reverse edge preserves the barrier. -/
theorem barrier_preserved (n S j : Nat) (hS : 1≤S)
    (hn : 2*n≤S*S) : 2*(n+j)≤(S+j)*(S+j) := by
  have h : 2*j≤2*S*j := Nat.mul_le_mul_right j (by omega)
  calc
    2*(n+j)≤S*S+2*j := by omega
    _≤(S+j)*(S+j) := by grind

theorem conservative_cutoff_reset (n S m k H : Nat)
    (he : n=k*m) (hlarge : H+2*k+2≤m) :
    2*(n+m)≤(S+m)*(S+m) := by
  exact cancellation_reset n S m k he (by omega)

theorem rational_cutoff_reset (n S m k H : Nat)
    (he : n=k*m) (hH : 3^k<2^H)
    (hlarge : H+(8*(k+1)+4)/5≤m) :
    2*(n+m)≤(S+m)*(S+m) := by
  have h2 : 2^k≤3^k := Nat.pow_le_pow_left (by decide : (2:Nat)≤3) k
  have hK : k<H := by
    by_cases h : k<H
    · exact h
    · have hh : 2^H≤2^k := Nat.pow_le_pow_right (by decide : (0:Nat)<2) (by omega)
      omega
  exact cancellation_reset n S m k he (by omega)

#print axioms denominator_size_step
#print axioms cancellation_dominates_den
#print axioms late_cancel_small
#print axioms late_cancel_inside_bit_bound
#print axioms cancellation_reset
#print axioms barrier_preserved
#print axioms conservative_cutoff_reset
#print axioms rational_cutoff_reset
end BB6.Agent46DeepCancellationReset
