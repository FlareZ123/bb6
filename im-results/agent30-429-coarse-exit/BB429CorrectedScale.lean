import BB429CorrectedRange

namespace BB429.DoubleResonance
set_option maxRecDepth 10000

/-- A second leading exponent at least 2k+4 forces the physical scale
    above the first resonance coefficient. No additional scale-ratio
    hypothesis is required in this comparable-scale regime. -/
theorem corrected_scale_large (C B : List Bool) (k b : Nat) (m : Int)
    (hk : 1≤k) (hb : 4≤b)
    (hC : (4:Int)^k≤value C) (hC' : 3*value C≤4*(4:Int)^k)
    (hB : (4:Int)^(2*k+b)≤value B)
    (hscale : 27*value B=12*(1+12*value C)*m+9*(1+12*value C)^2-2*(count 0 C+firstSum 0 C)) :
    1+12*value C≤m ∧ 24≤m := by
  let A : Int := 4^k
  let c := 1+12*value C
  let Q := count 0 C+firstSum 0 C
  have hA : 0<A := Int.pow_pos (by decide)
  have hA4 : 4≤A := by
    have h := Nat.pow_le_pow_right (by decide : 0<4) hk
    dsimp [A]; exact_mod_cast h
  have hc : 12*A≤c ∧ c≤17*A := by
    dsimp [c]; change A≤value C at hC; change 3*value C≤4*A at hC'; omega
  have hc0 : 0<c := by omega
  have hcv : value C<4^(k+1) := by rw [Int.pow_succ]; change value C<A*4; omega
  have hN : 0≤count 0 C := (count_of_value_lt_power C 0 (k+1) hcv).1
  have hQ : 0≤Q := by
    have h := (firstSum_significant_bound C 0 (k+1) k hcv (by omega)).1
    dsimp [Q]; omega
  have hR : 256≤(4:Int)^b := by
    have h := Nat.pow_le_pow_right (by decide : 0<4) hb
    exact_mod_cast h
  have hpow : (4:Int)^(2*k+b)=A*A*4^b := by
    dsimp [A]; rw [Int.pow_add,show 2*k=k+k by omega,Int.pow_add]
  rw [hpow] at hB
  have hB256 : 256*A*A≤value B := by
    have h := Int.mul_le_mul_of_nonneg_left hR (Int.mul_nonneg (by omega : 0≤A) (by omega : 0≤A))
    grind +ring
  have hc2 : c*c≤289*A*A := by
    have h := Int.mul_le_mul hc.2 hc.2 (by omega : 0≤c) (by omega : 0≤17*A)
    grind +ring
  change 27*value B=12*c*m+9*c^2-2*Q at hscale
  have hcm : 12*c*c≤12*c*m := by grind +ring
  have hcm' : c≤m := by
    by_cases hn : c≤m
    · exact hn
    ·
      have h := Int.mul_lt_mul_of_pos_left (show m<c by omega) (show 0<12*c by omega)
      omega
  exact ⟨hcm',by omega⟩

#print axioms corrected_scale_large
end BB429.DoubleResonance
