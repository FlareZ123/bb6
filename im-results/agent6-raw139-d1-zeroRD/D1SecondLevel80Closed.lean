import D1SecondLevel81Closed
import D10C19Parent
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent6D1SecondLevel80Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent6D1SecondLevel88OfParents
def c : PartialMachine := FAR.fromCodes [7,24,11,24,14,19,10,13,24,24,24,24]
namespace F
def frontier : List PartialMachine :=
  BB6.Agent6D1SecondLevel81Closed.F.frontier.filter
    (fun p => !(tableOK p c))
theorem frontier_length : frontier.length = 80 := by decide +kernel
end F

theorem cover_of_frontier (B : Nat) (hB : 40000 ≤ B)
    (h : ∀ p ∈ F.frontier, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p := by
  apply BB6.Agent6D1SecondLevel81Closed.cover_of_frontier B (by omega)
  intro p hp
  by_cases he : tableOK p c = true
  · rw [tableOK_sound p _ he]
    exact cover_mono hB D10C19.cover
  · exact h p (List.mem_filter.mpr ⟨hp, by simpa using he⟩)

#print axioms F.frontier_length
#print axioms cover_of_frontier
end BB6.Agent6D1SecondLevel80Closed
