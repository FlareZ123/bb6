import Box11E4B21Extend
import E4B18Cover
namespace BB6.Agent48Box11E4B18Extend
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode)
set_option maxHeartbeats 0

/-- Only B22 remains, independently of any executable residual census. -/
theorem source_weighted_of_one (B : Nat)
    (hB : BB6.Agent48Box11E4CounterExtend.cap ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4)
    (h22 : m (1,true) = decode 22 → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E4B21Extend.source_weighted_of_two B hB m hm he
  · intro hq k d hk hd
    exact Nat.le_trans (BB6.Agent48E4B18.source_weighted m hm he hq k d hk hd)
      (Nat.le_trans (by decide +kernel : 32893 ≤ 2^132)
        (Nat.le_trans BB6.Agent48E4B2Full.cap_ge_pow132 hB))
  · exact h22

#print axioms source_weighted_of_one
end BB6.Agent48Box11E4B18Extend
