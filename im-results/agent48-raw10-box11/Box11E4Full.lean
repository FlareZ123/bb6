import Box11E4B18Extend
import E4B22Cover
namespace BB6.Agent48Box11E4Full
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode)
set_option maxHeartbeats 0

theorem source_weighted (B : Nat)
    (hB : BB6.Agent48Box11E4CounterExtend.cap ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 4) : WeightedBound B m := by
  apply BB6.Agent48Box11E4B18Extend.source_weighted_of_one B hB m hm he
  intro hq k d hk hd
  exact Nat.le_trans (BB6.Agent48E4B22.source_weighted m hm he hq k d hk hd)
    (Nat.le_trans (by decide : 10553 ≤ 19721)
      (Nat.le_trans BB6.Agent48Box11E4CounterExtend.cap_ge_19721 hB))

#print axioms source_weighted
end BB6.Agent48Box11E4Full
