import BB429ComparableOffset

namespace BB429.DoubleResonance
open BB429.PrefixSeparation
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

/-- Complement the first n low digits, extending a short word with zeroes. -/
def missingDigits : Nat → List Bool → List Bool
  | 0,_ => []
  | n+1,[] => true :: missingDigits n []
  | n+1,b::bs => (!b) :: missingDigits n bs

theorem missingDigits_value (ds : List Bool) (n : Nat) (h : value ds<(4:Int)^n) :
    3*(value ds+value (missingDigits n ds))=(4:Int)^n-1 := by
  induction n generalizing ds with
  | zero =>
    have hv := (value_range ds).1
    simp [missingDigits,value] at h ⊢
    omega
  | succ n ih =>
    rw [Int.pow_succ] at h ⊢
    cases ds with
    | nil =>
      have hpos : 0<(4:Int)^n := Int.pow_pos (by decide)
      have hh := ih [] (by simp [value]; omega)
      simp [missingDigits,value] at hh ⊢
      omega
    | cons b bs =>
      have ht : value bs<(4:Int)^n := by cases b <;> simp [value] at h <;> omega
      have hh := ih bs ht
      cases b <;> simp [missingDigits,value] <;> omega

/-- A sharper first-cost bound linear in the significant exponent and
    independent of high zero padding. -/
theorem firstQ_linear (C : List Bool) (k : Nat)
    (hC : 3*value C≤4*(4:Int)^k) :
    0≤count 0 C+firstSum 0 C ∧
      count 0 C+firstSum 0 C≤(122*(k:Int)+142)*(4:Int)^k := by
  let A : Int := 4^k
  let N := count 0 C
  let Q := N+firstSum 0 C
  have hA : 1≤A := Int.pow_pos (by decide)
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; omega
  have hcount := count_of_value_lt_power C 0 (k+1) hcv
  have hfirst := firstSum_significant_bound C 0 (k+1) k hcv (by omega)
  change 0≤N ∧ N≤2*((k+1:Nat):Int) at hcount
  have hN : N≤(2*(k:Int)+2)*A := by
    have h := Int.mul_le_mul_of_nonneg_left hA (show 0≤2*(k:Int)+2 by omega)
    omega
  have hCA : value C≤2*A := by change 3*value C≤4*A at hC; omega
  have hfirst' := Int.mul_le_mul_of_nonneg_left hCA (show 0≤60*(k:Int)+70 by omega)
  change 0≤Q ∧ Q≤(122*(k:Int)+142)*A
  dsimp [Q]
  constructor <;> grind +ring

/-- In the offset-three sector, the complement of the first word must
    have size comparable to the physical scale. In particular its high
    digits are all ones whenever the scale is small relative to 4^k.
    This uses the exact second-resonance equation and a second Cantor gap;
    it is independent of any third-equation interval certificates. -/
theorem offset_three_missing_band (C B : List Bool) (k : Nat) (m : Int)
    (hm : 16*(k:Int)+32≤m)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hBhi : value B<(4:Int)^(2*k+4))
    (hscale : 27*value B=12*(1+12*value C)*m+9*(1+12*value C)^2-2*(count 0 C+firstSum 0 C)) :
    m≤32*value (missingDigits (k+1) C) ∧
      3*value (missingDigits (k+1) C)<2*m := by
  let A : Int := 4^k
  let c : Int := 1+12*value C
  let Q := count 0 C+firstSum 0 C
  let M := value (missingDigits (k+1) C)
  let E := value (missingDigits (2*k+4) B)
  let a := 16*A-c
  have hA : 0<A := Int.pow_pos (by decide)
  have hm0 : 0<m := by omega
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; omega
  have hcmax := missingDigits_value C (k+1) hcv
  rw [Int.pow_succ] at hcmax
  change 3*(value C+M)=A*4-1 at hcmax
  have hM : 0≤M := (value_range _).1
  have hE : 0≤E := (value_range _).1
  have ha : a=3+12*M := by dsimp [a,c]; omega
  have hc : 12*A≤c ∧ c≤16*A := by dsimp [c]; change A≤value C at hC; omega
  have ha0 : 0≤a ∧ a≤4*A := by dsimp [a]; omega
  have hQ := firstQ_linear C k hC'
  change 0≤Q ∧ Q≤(122*(k:Int)+142)*A at hQ
  have hBmax := missingDigits_value B (2*k+4) hBhi
  have hpow : (4:Int)^(2*k+4)=256*A*A := by
    rw [Int.pow_add,show 2*k=k+k by omega,Int.pow_add]
    dsimp [A]; grind +ring
  rw [hpow] at hBmax
  change 3*(value B+E)=256*A*A-1 at hBmax
  change 27*value B=12*c*m+9*c^2-2*Q at hscale
  have heq : 27*E=9*a*(32*A-a)-12*c*m+2*Q-9 := by
    have hc' : c=16*A-a := by dsimp [a]; omega
    rw [hc'] at hscale
    grind +ring
  have hupper : 9*a*(32*A-a)≤864*A+3456*A*M := by
    have h := Int.mul_le_mul_of_nonneg_left (show 32*A-a≤32*A by omega) ha0.1
    calc
      9*a*(32*A-a) = 9*(a*(32*A-a)) := by grind +ring
      _ ≤ 9*(a*(32*A)) := Int.mul_le_mul_of_nonneg_left h (by decide)
      _ = 864*A+3456*A*M := by rw [ha]; grind +ring
  have hcm := Int.mul_le_mul_of_nonneg_right hc.1 (show 0≤m by omega)
  have hQm := Int.mul_le_mul_of_nonneg_right (show 244*(k:Int)+1148≤36*m by omega) (show 0≤A by omega)
  have hlo : 108*A*m≤3456*A*M := by grind +ring
  have hlo' : m≤32*M := by
    apply (Int.mul_le_mul_left (show 0<108*A by omega)).mp
    grind +ring
  refine ⟨hlo',?_⟩
  have hMpos : 0<M := by omega
  have hMpos' : 0<lowValue (missingDigits (k+1) C) := by rw [lowValue_eq_value]; exact hMpos
  obtain ⟨xs,hxs⟩ := positive_repr (missingDigits (k+1) C) hMpos'
  rw [lowValue_eq_value] at hxs
  change M=normalizedWord 1 xs at hxs
  let P : Int := 4^xs.length
  have hP : 0<P := Int.pow_pos (by decide)
  have hPb := leading_bounds xs
  rw [←hxs] at hPb
  change P≤M ∧ 3*M≤4*P at hPb
  by_cases hsmall : 2*P<m
  · omega
  · have hmP : m≤2*P := by omega
    have hQP : Q≤16*A*P := by
      have h := Int.mul_le_mul_of_nonneg_right (show 122*(k:Int)+142≤16*P by omega) (show 0≤A by omega)
      grind +ring
    have hAP : 1≤A*P := Int.mul_pos hA hP
    have haP : 12*P≤a ∧ a≤3+16*P := by omega
    have hlow : 336*A*P≤a*(32*A-a) := by
      have h := Int.mul_le_mul haP.1 (show 28*A≤32*A-a by omega) (show 0≤28*A by omega) ha0.1
      grind +ring
    have hhigh : a*(32*A-a)≤96*A+512*A*P := by
      have h := Int.mul_le_mul haP.2 (show 32*A-a≤32*A by omega) (show 0≤32*A-a by omega) (show 0≤3+16*P by omega)
      grind +ring
    have hcm' : c*m≤32*A*P := by
      have h := Int.mul_le_mul hc.2 hmP (show 0≤m by omega) (show 0≤16*A by omega)
      grind +ring
    have hAP' : A≤A*P := by
      have h := Int.mul_le_mul_of_nonneg_left (show 1≤P by omega) (show 0≤A by omega)
      simpa using h
    have hElo : 256*A*P<3*E := by grind +ring
    have hEhi : E<256*A*P := by grind +ring
    have hpow' : (4:Int)^(k+xs.length+4)=256*A*P := by
      rw [Int.pow_add,Int.pow_add]
      dsimp [A,P]; grind +ring
    have hbelow : value (missingDigits (2*k+4) B)<(4:Int)^(k+xs.length+4) := by rw [hpow']; exact hEhi
    have hgap := cantor_below_power (missingDigits (2*k+4) B) (k+xs.length+4) hbelow
    rw [hpow'] at hgap
    change 3*E<256*A*P at hgap
    omega

#print axioms missingDigits_value
#print axioms firstQ_linear
#print axioms offset_three_missing_band
end BB429.DoubleResonance
