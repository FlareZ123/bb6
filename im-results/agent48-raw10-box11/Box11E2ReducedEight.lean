import Box11E2ReducedPair
import E2B4EightSymbols

namespace BB6.Agent48Box11E2ReducedEight
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
set_option maxHeartbeats 0

def rest : List (Array Nat) := BB6.Agent48Box11E2ReducedPair.residualCodes.drop 5
def residualCodes : List (Array Nat) := #[8,16,11,4,17,13,11,22,2,20,12,25] :: rest
theorem residual_count : residualCodes.length = 11 := by decide +kernel
theorem single_hole : residualCodes.all (fun a => a.toList.count 25 == 1) = true := by decide +kernel

theorem split : BB6.Agent48Box11E2ReducedPair.residualCodes =
    #[8,16,11,4,17,13,11,22,2,20,12,25] ::
    #[8,2,11,4,17,13,11,21,2,25,16,24] ::
    #[8,2,11,4,17,13,11,21,2,25,8,24] ::
    #[8,2,11,4,17,13,11,21,2,25,16,4] ::
    #[8,2,11,4,17,13,11,21,2,25,8,4] :: rest := by decide +kernel

theorem source_weighted (B : Nat) (hB : 27053 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ ds ∈ residualCodes, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E2ReducedPair.source_weighted B hB m hm he
  intro ds hd hc
  rw [split] at hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | hd
  · exact hres _ (by decide +kernel) hc
  · intro k d hk hdelay
    have h := BB6.Agent48E2B4EightSymbols.never true true m hc (k+1)
    rw [hk.2] at h
    contradiction
  · intro k d hk hdelay
    have h := BB6.Agent48E2B4EightSymbols.never false true m hc (k+1)
    rw [hk.2] at h
    contradiction
  · intro k d hk hdelay
    have h := BB6.Agent48E2B4EightSymbols.never true false m hc (k+1)
    rw [hk.2] at h
    contradiction
  · intro k d hk hdelay
    have h := BB6.Agent48E2B4EightSymbols.never false false m hc (k+1)
    rw [hk.2] at h
    contradiction
  · exact hres ds (by simp only [residualCodes,List.mem_cons]; exact Or.inr hd) hc

#print axioms source_weighted
#print axioms residual_count
#print axioms single_hole
end BB6.Agent48Box11E2ReducedEight
