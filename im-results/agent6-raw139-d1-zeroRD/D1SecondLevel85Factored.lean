import D1SecondLevel88OfParents
set_option maxHeartbeats 0
namespace BB6.Agent6D1SecondLevel85Factored
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent6D1SecondLevel88OfParents

def c4 : PartialMachine := FAR.fromCodes [7,24,11,24,14,4,6,13,24,24,24,24]
def c6 : PartialMachine := FAR.fromCodes [7,24,11,24,14,6,6,13,24,24,24,24]
def c9 : PartialMachine := FAR.fromCodes [7,24,11,24,14,9,6,13,24,24,24,24]
def closed : List PartialMachine := [c4,c6,c9]
def frontier : List PartialMachine := F.frontier.filter (fun p => !(closed.any (tableOK p)))
theorem frontier_length : frontier.length = 85 := by decide +kernel

theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h8 : Cover (WeightedBound 3000) BB6.Agent6D1EightReduce.p)
    (h9 : Cover (WeightedBound 3000) BB6.Agent6D1NineReduce.p)
    (h64 : Cover (WeightedBound 3000) c4)
    (h66 : Cover (WeightedBound 3000) c6)
    (h69 : Cover (WeightedBound 3000) c9)
    (h : ∀ p ∈ frontier, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p := by
  apply BB6.Agent6D1SecondLevel88OfParents.cover_of_frontier B hB h8 h9
  intro p hp
  by_cases he : closed.any (tableOK p) = true
  · obtain ⟨q,hq,he⟩ := List.any_eq_true.mp he
    rw [tableOK_sound p q he]
    simp [closed] at hq
    rcases hq with rfl | rfl | rfl
    · exact cover_mono hB h64
    · exact cover_mono hB h66
    · exact cover_mono hB h69
  · exact h p (List.mem_filter.mpr ⟨hp, by simpa using he⟩)

#print axioms cover_of_frontier
#print axioms frontier_length
end BB6.Agent6D1SecondLevel85Factored
