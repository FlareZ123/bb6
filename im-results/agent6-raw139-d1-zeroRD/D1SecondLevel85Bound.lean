import D1SecondLevel88OfParents
import D1ResidualFilter
import D6C6Parent
import D1EightAll
import D1D9Parent
set_option maxHeartbeats 0
namespace BB6.Agent6D1SecondLevel85Bound
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent6D1ResidualFilter

def c6 : PartialMachine := FAR.fromCodes [7,24,11,24,14,6,6,13,24,24,24,24]
def closed6 : List PartialMachine := [c4,c6,c9]
def frontier : List PartialMachine := residual BB6.Agent6D1SecondLevel88OfParents.F.frontier closed6

theorem frontier_length : frontier.length = 85 := by decide +kernel

theorem nine : Cover (WeightedBound 3000) BB6.Agent6D1NineReduce.p := by
  have he : BB6.Agent6D1NineReduce.p = FAR.fromCodes [7,24,11,24,14,24,9,13,24,24,24,24] :=
    tableOK_sound _ _ (by decide)
  rw [he]
  exact BB6.Agent6D1D9.cover

theorem closedCover (B : Nat) (hB : 3000 ≤ B) : ∀ p ∈ closed6, Cover (WeightedBound B) p := by
  intro p hp
  simp [closed6] at hp
  rcases hp with rfl | rfl | rfl
  · exact mono hB D6C4.cover
  · exact mono hB D6C6.cover
  · exact mono hB D6C9.cover

theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h : ∀ p ∈ frontier, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p :=
  BB6.Agent6D1SecondLevel88OfParents.cover_of_frontier B hB BB6.Agent6D1EightAll.cover nine
    (restore _ closed6 (closedCover B hB) h)

#print axioms nine
#print axioms cover_of_frontier
#print axioms frontier_length
end BB6.Agent6D1SecondLevel85Bound
