import BB429CorrectedRectangle
namespace BB429.DoubleResonance
open BB429.PrefixSeparation

/-- Retaining the correction does not change the candidate third leading
    exponent when the second power is at least 64 times the first squared. -/
theorem corrected_third_bounds (A c H J B D E : Int)
    (hA : 0<A) (hH : 0<H) (hJ : 0<J) (hc : 12*A≤c) (hc' : c≤17*A)
    (hb : H≤B) (hb' : 3*B≤4*H) (hscale : H*H=16*A*J)
    (hR : 64*A*A≤H) (hE : 0≤E) (hrel : 100*E≤243*H)
    (hlo : correctedMain c B-216*c*D≤E*B)
    (hhi : 216*c*D-correctedMain c B≤E*B) : J<3*D ∧ D<4*J := by
  have hc0 : 0<c := by omega
  have hb0 : 0<B := by omega
  have hcc := Int.mul_le_mul hc' hc' (by omega : 0≤c) (by omega : 0≤17*A)
  have hcb : 64*c*c≤289*B := by grind +ring
  have hcorr := Int.mul_le_mul_of_nonneg_right hcb (show 0≤B by omega)
  have he := Int.mul_le_mul_of_nonneg_right (show 100*E≤243*B by omega) (show 0≤B by omega)
  have hccB := Int.mul_nonneg (Int.mul_nonneg (show 0≤c by omega) (show 0≤c by omega)) (show 0≤B by omega)
  have hmain : 40*243*(B*B)≤100*216*c*D := by unfold correctedMain at hlo; grind +ring
  have hmain' : 100*216*c*D≤101*243*(B*B) := by unfold correctedMain at hhi; grind +ring
  have hb2 := Int.mul_le_mul hb hb (by omega) (by omega)
  have hb2' := Int.mul_le_mul hb' hb' (by omega : 0≤3*B) (by omega : 0≤4*H)
  have hcJ := Int.mul_le_mul_of_nonneg_right hc (by omega : 0≤J)
  have hcJ' := Int.mul_le_mul_of_nonneg_right hc' (by omega : 0≤J)
  have hAJ := Int.mul_pos hA hJ
  have hlow : c*J<c*(3*D) := by grind +ring
  have hhigh : c*D<c*(4*J) := by grind +ring
  exact ⟨(Int.mul_lt_mul_left hc0).mp hlow,(Int.mul_lt_mul_left hc0).mp hhigh⟩

/-- The wider corrected lower bound still excludes the preceding Cantor
    cylinder, whose greatest possible value is one third of J. -/
theorem corrected_leading_unique (ds : List Bool) (j : Nat)
    (hlo : (4:Int)^j<3*lowValue ds) (hhi : lowValue ds<4*(4:Int)^j) :
    ∃ xs, xs.length=j ∧ lowValue ds=normalizedWord 1 xs := by
  have hj : 0<(4:Int)^j := Int.pow_pos (by decide)
  obtain ⟨xs,hxs⟩ := positive_repr ds (by omega)
  have hb := leading_bounds xs
  rw [←hxs] at hb
  have mono (a b : Nat) (hab : a≤b) : (4:Int)^a≤4^b := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<4) hab
  have he : xs.length=j := by
    by_cases h : xs.length<j
    · have hm := mono (xs.length+1) j (by omega)
      rw [Int.pow_succ] at hm
      omega
    · by_cases h' : j<xs.length
      · have hm := mono (j+1) xs.length (by omega)
        rw [Int.pow_succ] at hm
        omega
      · omega
  exact ⟨xs,he,hxs⟩

#print axioms corrected_third_bounds
#print axioms corrected_leading_unique
end BB429.DoubleResonance
