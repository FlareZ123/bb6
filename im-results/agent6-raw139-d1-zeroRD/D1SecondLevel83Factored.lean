import D1SecondLevel88OfParents
set_option maxHeartbeats 0
namespace BB6.Agent6D1SecondLevel83Factored
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent6D1SecondLevel88OfParents

def c (n : Nat) : PartialMachine := FAR.fromCodes [7,24,11,24,14,n,6,13,24,24,24,24]
def closed : List PartialMachine := [c 0,c 4,c 6,c 9,c 16]
def frontier : List PartialMachine := F.frontier.filter (fun p => !(closed.any (tableOK p)))
theorem frontier_length : frontier.length = 83 := by decide +kernel

theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h8 : Cover (WeightedBound 3000) BB6.Agent6D1EightReduce.p)
    (h9 : Cover (WeightedBound 3000) BB6.Agent6D1NineReduce.p)
    (h60 : Cover (WeightedBound 3000) (c 0))
    (h64 : Cover (WeightedBound 3000) (c 4))
    (h66 : Cover (WeightedBound 3000) (c 6))
    (h69 : Cover (WeightedBound 3000) (c 9))
    (h616 : Cover (WeightedBound 3000) (c 16))
    (h : ∀ p ∈ frontier, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p := by
  apply BB6.Agent6D1SecondLevel88OfParents.cover_of_frontier B hB h8 h9
  intro p hp
  by_cases he : closed.any (tableOK p) = true
  · obtain ⟨q,hq,he⟩ := List.any_eq_true.mp he
    rw [tableOK_sound p q he]
    simp [closed] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact cover_mono hB h60
    · exact cover_mono hB h64
    · exact cover_mono hB h66
    · exact cover_mono hB h69
    · exact cover_mono hB h616
  · exact h p (List.mem_filter.mpr ⟨hp, by simpa using he⟩)

#print axioms cover_of_frontier
#print axioms frontier_length
end BB6.Agent6D1SecondLevel83Factored
