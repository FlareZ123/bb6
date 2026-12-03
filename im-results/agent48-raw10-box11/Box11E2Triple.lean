import Box11E2B22Extend
import E2B1Cover
import E2B13Cover

namespace BB6.Agent48Box11E2Triple
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode)
set_option maxHeartbeats 0

def remainingB1 : List Nat := [4,20,24]

theorem source_weighted (B : Nat) (hB : 27053 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ b ∈ remainingB1, m (1,true) = decode b → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E2B22Extend.source_weighted B hB m hm he
  intro b hb hq
  simp only [BB6.Agent48Box11E2B22Extend.remainingB1, List.mem_cons,
    List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · intro k d hk hd
    exact Nat.le_trans (BB6.Agent48E2B1.source_weighted m hm he hq k d hk hd)
      (Nat.le_trans (by decide : 1005 ≤ 27053) hB)
  · exact hres 4 (by decide) hq
  · intro k d hk hd
    exact Nat.le_trans (BB6.Agent48E2B13.source_weighted m hm he hq k d hk hd)
      (Nat.le_trans (by decide : 1005 ≤ 27053) hB)
  · exact hres 20 (by decide) hq
  · exact hres 24 (by decide) hq

#print axioms source_weighted
end BB6.Agent48Box11E2Triple
