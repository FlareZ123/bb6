import Raw133A30A5X02Kid02

namespace BB6.Agent30Raw133A5X02
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actualChild : PartialMachine := child ⟨false,false,2⟩
def frontier := residuals actualChild 6 kid02
theorem frontier_count : frontier.length = 0 := by decide +kernel
theorem frontier_empty : frontier = [] := List.length_eq_zero_iff.mp frontier_count
theorem child_cover (B : Nat) (hb : 1000000 ≤ B) : Cover (WeightedBound B) actualChild := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000000 B actualChild 6 kid02 hb (by omega)
    (support6 actualChild) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked02
  · intro e he m' hm'
    change e ∈ frontier at he
    rw [frontier_empty] at he
    contradiction
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm
#print axioms child_cover
#print axioms frontier_count
end BB6.Agent30Raw133A5X02
