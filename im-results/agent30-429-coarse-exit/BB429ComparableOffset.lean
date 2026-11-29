import BB429CorrectedScale

namespace BB429.DoubleResonance
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

/-- The Cantor gap immediately below any leading power, with arbitrary
    high zero padding. -/
theorem cantor_below_power (ds : List Bool) (n : Nat) (h : value ds<(4:Int)^n) :
    3*value ds<(4:Int)^n := by
  induction n generalizing ds with
  | zero =>
    have hv := (value_range ds).1
    simp at h ⊢
    omega
  | succ n ih =>
    rw [Int.pow_succ] at h ⊢
    cases ds with
    | nil => simp [value]; exact Int.mul_pos (Int.pow_pos (by decide)) (by decide)
    | cons b bs =>
      have ht : value bs<(4:Int)^n := by cases b <;> simp [value] at h <;> omega
      have hh := ih bs ht
      cases b <;> simp [value] <;> omega

private theorem succ_le_pow4_offset (k : Nat) : (k:Int)+1≤(4:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ,Int.natCast_succ]; omega

/-- The weighted first-word cost has a uniform quadratic bound in its
    leading power, including arbitrary padding. -/
theorem firstQ_bound (C : List Bool) (k : Nat)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k) :
    0≤count 0 C+firstSum 0 C ∧ count 0 C+firstSum 0 C≤142*((4:Int)^k)^2 := by
  let A : Int := 4^k
  let N := count 0 C
  let Q := N+firstSum 0 C
  have hA : 1≤A := Int.pow_pos (by decide)
  have hAk : (k:Int)+1≤A := succ_le_pow4_offset k
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; omega
  have hcount := count_of_value_lt_power C 0 (k+1) hcv
  have hfirst := firstSum_significant_bound C 0 (k+1) k hcv (by omega)
  change 0≤N ∧ N≤2*((k+1:Nat):Int) at hcount
  have hN : 0≤N ∧ N≤2*A := by omega
  have hCA : value C≤2*A := by change 3*value C≤4*A at hC'; omega
  have hCA0 : 0≤value C := (value_range C).1
  have hA2 : A≤A*A := by
    have h := Int.mul_le_mul_of_nonneg_left hA (by omega : 0≤A)
    simpa using h
  have hfirst' : firstSum 0 C≤140*(A*A) := by
    have h1 := Int.mul_le_mul_of_nonneg_right (show 60*(k:Int)+70≤70*A by omega) hCA0
    have h2 := Int.mul_le_mul_of_nonneg_left hCA (show 0≤70*A by omega)
    grind +ring
  change 0≤Q ∧ Q≤142*A^2
  dsimp [Q]
  constructor <;> grind +ring

/-- Every physical double-resonance second word has significant exponent
    at least 2k+3. This proves that offset 3 is the first possible case,
    not an arbitrary truncation of the corrected-polynomial method. -/
theorem comparable_offset_lower (C B : List Bool) (k : Nat) (m : Int)
    (hm : 0≤m) (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hscale : 27*value B=12*(1+12*value C)*m+9*(1+12*value C)^2-2*(count 0 C+firstSum 0 C)) :
    (4:Int)^(2*k+3)≤value B := by
  let A : Int := 4^k
  let c := 1+12*value C
  let Q := count 0 C+firstSum 0 C
  have hA : 0<A := Int.pow_pos (by decide)
  have hAA : 0<A*A := Int.mul_pos hA hA
  have hc : 12*A≤c := by dsimp [c]; change A≤value C at hC; omega
  have hQ : Q≤142*A^2 := (firstQ_bound C k hC hC').2
  have hc2 : 144*A*A≤c*c := by
    have h := Int.mul_le_mul hc hc (by omega : 0≤12*A) (by omega : 0≤c)
    grind +ring
  have hcm : 0≤c*m := Int.mul_nonneg (by omega) hm
  change 27*value B=12*c*m+9*c^2-2*Q at hscale
  have hpow : (4:Int)^(2*k+3)=64*A*A := by
    rw [Int.pow_add,show 2*k=k+k by omega,Int.pow_add]
    dsimp [A]; grind +ring
  by_cases h : (4:Int)^(2*k+3)≤value B
  · exact h
  · have hsmall := cantor_below_power B (2*k+3) (by omega)
    rw [hpow] at hsmall
    exfalso
    grind +ring

/-- If the older narrow physical budget c≤m holds, the entire offset-3
    branch is impossible. Together with corrected_scale_large this makes
    the scale separation threshold exact in the comparable regime. -/
theorem comparable_offset_narrow (C B : List Bool) (k : Nat) (m : Int)
    (hcm : 1+12*value C≤m)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hscale : 27*value B=12*(1+12*value C)*m+9*(1+12*value C)^2-2*(count 0 C+firstSum 0 C)) :
    (4:Int)^(2*k+4)≤value B := by
  let A : Int := 4^k
  let c := 1+12*value C
  let Q := count 0 C+firstSum 0 C
  have hA : 0<A := Int.pow_pos (by decide)
  have hAA : 0<A*A := Int.mul_pos hA hA
  have hc : 12*A≤c := by dsimp [c]; change A≤value C at hC; omega
  have hQ : Q≤142*A^2 := (firstQ_bound C k hC hC').2
  have hc2 : 144*A*A≤c*c := by
    have h := Int.mul_le_mul hc hc (by omega : 0≤12*A) (by omega : 0≤c)
    grind +ring
  have hcm' : c*c≤c*m := Int.mul_le_mul_of_nonneg_left hcm (by omega)
  change 27*value B=12*c*m+9*c^2-2*Q at hscale
  have hpow : (4:Int)^(2*k+4)=256*A*A := by
    rw [Int.pow_add,show 2*k=k+k by omega,Int.pow_add]
    dsimp [A]; grind +ring
  by_cases h : (4:Int)^(2*k+4)≤value B
  · exact h
  · have hsmall := cantor_below_power B (2*k+4) (by omega)
    rw [hpow] at hsmall
    exfalso
    grind +ring

#print axioms comparable_offset_lower
#print axioms comparable_offset_narrow
end BB429.DoubleResonance
