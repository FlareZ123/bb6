import Std
import Lean

namespace Agent27.G16.PeriodicPair

theorem abs_pow_multiple (k : Nat) (a : Int) (ha : a ≠ 0) :
    2^k ≤ ((2:Int)^k*a).natAbs := by
  have hp : 1 ≤ a.natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_pow]
  change 2^k ≤ 2^k*a.natAbs
  simpa using Nat.mul_le_mul_left (2^k) hp

theorem pow_split (a b : Nat) (h : a ≤ b) :
    (2:Int)^b = (2:Int)^a * (2:Int)^(b-a) := by
  rw [← Int.pow_add]
  congr 1
  omega

/-- A nonzero integer of small enough magnitude cannot hide a nonzero
    multiple of a large dyadic scale beside a smaller power of two. -/
theorem dyadic_separation (H j k : Nat) (L C : Int)
    (hL : L ≠ 0) (hgap : (H+1)*L.natAbs < 2^k)
    (heq : L = (H:Int)*(2:Int)^j + (2:Int)^k*C) :
    C = 0 := by
  have hle : L.natAbs ≤ (H+1)*L.natAbs := by
    simpa using Nat.mul_le_mul_right L.natAbs (show 1≤H+1 by omega)
  have hsmall := Nat.lt_of_le_of_lt hle hgap
  have hj : j < k := by
    by_cases hy : j<k
    · exact hy
    have hn : k≤j := by omega
    let a : Int := (H:Int)*(2:Int)^(j-k)+C
    have hf : L = (2:Int)^k*a := by
      rw [heq,pow_split k j hn]
      simp [a,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    have ha : a ≠ 0 := by
      intro hz
      apply hL
      rw [hf,hz,Int.mul_zero]
    have hh := abs_pow_multiple k a ha
    rw [← hf] at hh
    omega
  let a : Int := (H:Int)+(2:Int)^(k-j)*C
  have hf : L = (2:Int)^j*a := by
    rw [heq,pow_split j k (by omega)]
    simp [a,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have ha : a ≠ 0 := by
    intro hz
    apply hL
    rw [hf,hz,Int.mul_zero]
  have hJ := abs_pow_multiple j a ha
  rw [← hf] at hJ
  by_cases hC : C=0
  · exact hC
  have hCsize := abs_pow_multiple k C hC
  have hdiff : L-(H:Int)*(2:Int)^j = (2:Int)^k*C := by omega
  have htri := Int.natAbs_sub_le L ((H:Int)*(2:Int)^j)
  rw [hdiff] at htri
  have hR : ((H:Int)*(2:Int)^j).natAbs = H*2^j := by
    simp [Int.natAbs_mul,Int.natAbs_pow]
  rw [hR] at htri
  have hmul := Nat.mul_le_mul_left H hJ
  have hsum : L.natAbs + H*L.natAbs = (H+1)*L.natAbs := by
    rw [Nat.add_mul]
    omega
  omega

theorem pow_even (n : Nat) (hn : 0<n) : (2:Int)^n % 2 = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Int.pow_succ]
    omega

/-- Exact dyadic phase factor.  W is the weighted full period, V its
    first r entries.  Only the truncation congruence is required. -/
theorem phase_odd_factor (N r : Nat) (hN : 0<N) (hr : r≤N)
    (W V l : Int) (hw : ∃ t : Int, W=V+(2:Int)^r*t) :
    ∃ C : Int, C%2=1 ∧
      2*(W+((2:Int)^N-1)*V)+((2:Int)^N-1)*(2:Int)^r+
        l*((2:Int)^N-1)*(2:Int)^(r+1)=(2:Int)^r*C := by
  obtain ⟨t,ht⟩ := hw
  let H : Int := (2:Int)^N-1
  let u : Int := t+(2:Int)^(N-r)*V
  have hsum : W+H*V=(2:Int)^r*u := by
    rw [ht]
    dsimp [H,u]
    rw [Int.sub_mul,pow_split r N hr]
    simp only [Int.one_mul,Int.mul_add,Int.mul_assoc]
    omega
  let C : Int := 2*u+H+2*l*H
  have hH : H%2=1 := by
    have hh := pow_even N hN
    dsimp [H]
    omega
  have hC : C%2=1 := by
    have hp : (2*l*H)%2=0 := by
      rw [Int.mul_assoc]
      omega
    dsimp [C]
    omega
  refine ⟨C,hC,?_⟩
  change 2*(W+H*V)+H*(2:Int)^r+l*H*(2:Int)^(r+1)=(2:Int)^r*C
  rw [hsum,Int.pow_succ]
  dsimp [C]
  simp only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

/-- The large-index case of the periodic-pair Mersenne equation. Its
    explicit assumptions are exactly those proved by the weighted sums. -/
theorem late_resonance (H j k : Nat) (L C : Int)
    (hH : H%2=1) (hC : C%2=1) (hj : j≤k)
    (hgap : (H+1)*L.natAbs < 2^k)
    (heq : L=(H:Int)*(2:Int)^j+(2:Int)^k*C) :
    L=0 ∧ j=k ∧ C=-(H:Int) := by
  have hz : L=0 := by
    by_cases hn : L=0
    · exact hn
    have h := dyadic_separation H j k L C hn hgap heq
    omega
  have hjk : j=k := by
    by_cases hn : j=k
    · exact hn
    have hpos : 0<k-j := by omega
    have hf : (2:Int)^j*((H:Int)+(2:Int)^(k-j)*C)=0 := by
      rw [Int.mul_add,← Int.mul_assoc,← Int.pow_add]
      rw [show j+(k-j)=k by omega,Int.mul_comm ((2:Int)^j) (H:Int)]
      omega
    have hmul : (2:Int)^j*((H:Int)+(2:Int)^(k-j)*C)=(2:Int)^j*0 := by
      simpa using hf
    have hc := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int)≠0)) hmul
    have hp := pow_even (k-j) hpos
    have hp' : ((2:Int)^(k-j)*C)%2=0 := by
      rw [Int.mul_emod,hp]
      simp
    omega
  subst k
  have hf : (2:Int)^j*((H:Int)+C)=(2:Int)^j*0 := by
    rw [Int.mul_add,Int.mul_comm ((2:Int)^j) (H:Int)]
    simp only [Int.mul_zero]
    omega
  have hc := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int)≠0)) hf
  exact ⟨hz,rfl,by omega⟩

end Agent27.G16.PeriodicPair

#print axioms Agent27.G16.PeriodicPair.dyadic_separation
#print axioms Agent27.G16.PeriodicPair.phase_odd_factor
#print axioms Agent27.G16.PeriodicPair.late_resonance
