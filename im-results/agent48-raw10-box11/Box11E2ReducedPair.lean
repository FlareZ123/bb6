import Box11E2Reduced
import E2B4Pair

namespace BB6.Agent48Box11E2ReducedPair
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
set_option maxHeartbeats 0

def residualCodes : List (Array Nat) := BB6.Agent48Box11E2Reduced.residualCodes.drop 2
theorem residual_count : residualCodes.length = 15 := by decide +kernel
theorem single_hole : residualCodes.all (fun a => a.toList.count 25 == 1) = true := by decide +kernel

theorem split : BB6.Agent48Box11E2Reduced.residualCodes =
    #[8,25,11,4,17,13,11,24,2,13,14,18] ::
    #[8,25,11,4,17,13,11,24,2,5,14,18] :: residualCodes := by decide +kernel

theorem source_weighted (B : Nat) (hB : 27053 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ ds ∈ residualCodes, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E2Reduced.source_weighted B hB m hm he
  intro ds hd hc
  rw [split] at hd
  simp only [List.mem_cons] at hd
  rcases hd with rfl | rfl | hd
  · intro k d hk hdelay
    have h := BB6.Agent48E2B4Pair.never13 m hc (k+1)
    rw [hk.2] at h
    contradiction
  · intro k d hk hdelay
    have h := BB6.Agent48E2B4Pair.never5 m hc (k+1)
    rw [hk.2] at h
    contradiction
  · exact hres ds hd hc

#print axioms source_weighted
#print axioms residual_count
#print axioms single_hole
end BB6.Agent48Box11E2ReducedPair
