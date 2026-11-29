import D1SecondLevel83Closed
import D6C2Parent
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1SecondLevel82Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent6D1SecondLevel88OfParents
namespace F
open BB6.Agent6D1SecondLevel83Factored
def frontier : List PartialMachine :=
  BB6.Agent6D1SecondLevel83Factored.frontier.filter
    (fun p => !(tableOK p (c 2)))
theorem frontier_length : frontier.length = 82 := by decide +kernel
end F

theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h : ∀ p ∈ F.frontier, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p := by
  apply BB6.Agent6D1SecondLevel83Closed.cover_of_frontier B hB
  intro p hp
  by_cases he : tableOK p (BB6.Agent6D1SecondLevel83Factored.c 2) = true
  · rw [tableOK_sound p _ he]
    exact cover_mono hB D6C2.cover
  · exact h p (List.mem_filter.mpr ⟨hp, by simpa using he⟩)

#print axioms F.frontier_length
#print axioms cover_of_frontier
end BB6.Agent6D1SecondLevel82Closed
