import Box11E2ReducedCycle
import E2B20CounterInvariant

namespace BB6.Agent48Box11E2ReducedCounter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent49BoxBridge BB6.Agent48Box12
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (decode fromCodes)
set_option maxHeartbeats 0

def residualCodes : List (Array Nat) := [
  #[8,16,11,4,17,13,11,22,2,20,12,25],
  #[8,2,11,20,17,13,11,1,2,21,25,5],
  #[8,4,11,20,17,13,11,1,2,23,25,6],
  #[8,10,11,20,17,13,11,5,2,22,4,25],
  #[8,10,11,20,17,13,11,13,2,22,4,25],
  #[8,21,11,20,17,13,11,13,2,22,20,25]]
theorem residual_count : residualCodes.length = 6 := by decide +kernel
theorem single_hole : residualCodes.all (fun a => a.toList.count 25 == 1) = true := by decide +kernel
theorem cover : BB6.Agent48Box11E2ReducedCycle.residualCodes.all
    (fun ds => ds == #[8,10,11,20,17,13,11,8,2,22,4,25] ||
      ds == #[8,10,11,20,17,13,11,16,2,22,4,25] ||
      ds == #[8,10,11,20,17,13,11,17,2,22,4,25] || residualCodes.contains ds) = true := by decide +kernel

theorem source_weighted (B : Nat) (hB : 27053 ≤ B)
    (m : Machine) (hm : Fits raw10Remainder[11]! m)
    (he : m (4,false) = decode 2)
    (hres : ∀ ds ∈ residualCodes, compatible (fromCodes ds) m → WeightedBound B m) :
    WeightedBound B m := by
  apply BB6.Agent48Box11E2ReducedCycle.source_weighted B hB m hm he
  intro ds hd hc
  have hh := List.all_eq_true.mp cover ds hd
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hh
  rcases hh with ((h|h)|h)|h
  · subst ds
    intro k d hk hdelay
    have h := BB6.Agent48E2B20Counter.never .a m hc (k+1)
    rw [hk.2] at h
    contradiction
  · subst ds
    intro k d hk hdelay
    have h := BB6.Agent48E2B20Counter.never .b m hc (k+1)
    rw [hk.2] at h
    contradiction
  · subst ds
    intro k d hk hdelay
    have h := BB6.Agent48E2B20Counter.never .c m hc (k+1)
    rw [hk.2] at h
    contradiction
  · exact hres ds h hc

#print axioms source_weighted
#print axioms residual_count
#print axioms single_hole
end BB6.Agent48Box11E2ReducedCounter
