import Box11E2HostedCut
import E2B14Cover
import E2B15Cover
import E2B17Cover
import E2B21Cover

namespace BB6.Agent48Box11E2Extend
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode)
set_option maxHeartbeats 0

def remainingB1 : List Nat := [1,4,13,20,22,24]

/-- Consume the four new hosted roots at any common bound of at least 10005.
    Exactly six whole B1 domains remain explicit hypotheses. -/
theorem source_weighted (B : Nat) (hB : 10005 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ b ∈ remainingB1, m (1,true) = decode b → WeightedBound B m) :
    WeightedBound B m := by
  by_cases hg : WeightedBound B m
  · exact hg
  · have H := BB6.Agent48Box11E2HostedCut.cut m hm he
      (by intro hq; exact False.elim (hg (hres 1 (by decide) hq)))
      (by intro hq; exact False.elim (hg (hres 13 (by decide) hq)))
      (BB6.Agent48E2B17.source_weighted m hm he)
      (by
        intro b hb hq
        exfalso
        apply hg
        simp only [BB6.Agent48Box11E2HostedCut.remainingB1,List.mem_cons,List.mem_nil_iff,or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hres 4 (by decide) hq
        · intro k d hk hd
          exact Nat.le_trans (BB6.Agent48E2B14.source_weighted m hm he hq k d hk hd) hB
        · intro k d hk hd
          exact Nat.le_trans (BB6.Agent48E2B15.source_weighted m hm he hq k d hk hd)
            (Nat.le_trans (by decide : 1005 ≤ 10005) hB)
        · exact hres 20 (by decide) hq
        · intro k d hk hd
          exact Nat.le_trans (BB6.Agent48E2B21.source_weighted m hm he hq k d hk hd)
            (Nat.le_trans (by decide : 5005 ≤ 10005) hB)
        · exact hres 22 (by decide) hq
        · exact hres 24 (by decide) hq)
    intro k d hk hd
    exact Nat.le_trans (H k d hk hd) hB

#print axioms source_weighted
end BB6.Agent48Box11E2Extend
