import Box11E2Extend
import E2B22Cover

namespace BB6.Agent48Box11E2B22Extend
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode)
set_option maxHeartbeats 0

def remainingB1 : List Nat := [1,4,13,20,24]

theorem source_weighted (B : Nat) (hB : 27053 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ b ∈ remainingB1, m (1,true) = decode b → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E2Extend.source_weighted B
    (Nat.le_trans (by decide : 10005 ≤ 27053) hB) m hm he
  intro b hb hq
  by_cases h : b = 22
  · subst b
    intro k d hk hd
    exact Nat.le_trans (BB6.Agent48E2B22.source_weighted m hm he hq k d hk hd) hB
  · apply hres b _ hq
    simp only [BB6.Agent48Box11E2Extend.remainingB1, List.mem_cons,
      List.mem_nil_iff, or_false] at hb
    simp only [remainingB1, List.mem_cons, List.mem_nil_iff, or_false]
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

#print axioms source_weighted
end BB6.Agent48Box11E2B22Extend
