import Box11E2ReducedCounter
import E2B20LateF1Weighted

namespace BB6.Agent48Box11E2ReducedLate
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
set_option maxHeartbeats 0

def residualCodes : List (Array Nat) := [
  #[8,16,11,4,17,13,11,22,2,20,12,25],
  #[8,2,11,20,17,13,11,1,2,21,25,5],
  #[8,4,11,20,17,13,11,1,2,23,25,6],
  #[8,10,11,20,17,13,11,5,2,22,4,25],
  #[8,10,11,20,17,13,11,13,2,22,4,25]]

theorem residual_count : residualCodes.length = 5 := by decide +kernel
theorem single_hole : residualCodes.all (fun a => a.toList.count 25 == 1) = true := by decide +kernel
theorem exact_leaf : BB6.Agent48LateF1.codes =
    #[8,21,11,20,17,13,11,13,2,22,20,25] := by decide +kernel
theorem cover : BB6.Agent48Box11E2ReducedCounter.residualCodes.all
    (fun ds => ds == #[8,21,11,20,17,13,11,13,2,22,20,25] ||
      residualCodes.contains ds) = true := by decide +kernel

/-- Consume the checked 580812719-step first-hole cylinder, preserving
the weighted blank-prefix allowance and all remaining five obligations. -/
theorem source_weighted (B : Nat) (hB : 580812725 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ ds ∈ residualCodes, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E2ReducedCounter.source_weighted B (by omega) m hm he
  intro ds hd hc
  have hh := List.all_eq_true.mp cover ds hd
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hh
  rcases hh with h|h
  · subst ds
    rw [← exact_leaf] at hc
    exact BB6.Agent48LateF1.weighted B hB m hc
  · exact hres ds h hc

#print axioms source_weighted
#print axioms residual_count
#print axioms single_hole
end BB6.Agent48Box11E2ReducedLate
