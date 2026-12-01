import Std
namespace BB6.Agent46WindowScreen

/-- The complementary high window excludes a candidate correction identified
    by the low window.  H is the discarded power of two, B = H*M. -/
theorem high_end_necessary (B H M W R J delta : Int)
    (hH : 1 ≤ H) (hW : 0 ≤ W) (hB : B = H*M)
    (hR : R = delta*(B+3))
    (hlo : -(4*W*H) ≤ R-H*J) (hhi : R-H*J ≤ 4*W*H)
    (hdl : -(3*W) ≤ delta) (hdu : delta ≤ 3*W) :
    -(13*W) ≤ M*delta-J ∧ M*delta-J ≤ 13*W := by
  have hEq : H*(M*delta-J) = R-H*J-3*delta := by
    rw [hR,hB,Int.mul_add,Int.mul_sub]
    have he : delta*(H*M) = H*(M*delta) := by ac_rfl
    rw [he,Int.mul_comm delta 3]
    omega
  have hh : W ≤ W*H := by
    simpa using Int.mul_le_mul_of_nonneg_left hH hW
  have hl : -(13*W*H) ≤ H*(M*delta-J) := by
    rw [hEq, show 13*W*H = 13*(W*H) by ac_rfl,
      show 4*W*H = 4*(W*H) by ac_rfl] at *
    omega
  have hu : H*(M*delta-J) ≤ 13*W*H := by
    rw [hEq,show 13*W*H = 13*(W*H) by ac_rfl,
      show 4*W*H = 4*(W*H) by ac_rfl] at *
    omega
  constructor
  · apply (Int.mul_le_mul_left (show 0 < H by omega)).mp
    simpa only [Int.mul_neg,Int.neg_mul, Int.mul_comm H (13*W)] using hl
  · apply (Int.mul_le_mul_left (show 0 < H by omega)).mp
    simpa only [Int.mul_comm H (13*W)] using hu

#print axioms high_end_necessary
end BB6.Agent46WindowScreen
