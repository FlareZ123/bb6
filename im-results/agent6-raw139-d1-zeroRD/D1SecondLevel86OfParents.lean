import D1SecondLevel87OfParents
import D6C6Parent
set_option maxHeartbeats 0
namespace BB6.Agent6D1SecondLevel86OfParents
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent6D1ResidualFilter

def c6 : PartialMachine := FAR.fromCodes [7,24,11,24,14,6,6,13,24,24,24,24]
def frontier : List PartialMachine := residual BB6.Agent6D1SecondLevel87OfParents.frontier [c6]
theorem frontier_length : frontier.length = 86 := by decide +kernel

theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h8 : Cover (WeightedBound 3000) BB6.Agent6D1EightReduce.p)
    (h92 : Cover (WeightedBound 3000) (BB6.Agent6D1NineReduce.sub (BB6.Agent6D1NineReduce.move 2)))
    (h96 : Cover (WeightedBound 3000) (BB6.Agent6D1NineReduce.sub (BB6.Agent6D1NineReduce.move 6)))
    (h916 : Cover (WeightedBound 3000) (BB6.Agent6D1NineReduce.sub (BB6.Agent6D1NineReduce.move 16)))
    (h918 : Cover (WeightedBound 3000) (BB6.Agent6D1NineReduce.sub (BB6.Agent6D1NineReduce.move 18)))
    (h919 : Cover (WeightedBound 3000) (BB6.Agent6D1NineReduce.sub (BB6.Agent6D1NineReduce.move 19)))
    (h : ∀ p ∈ frontier, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p := by
  apply BB6.Agent6D1SecondLevel87OfParents.cover_of_frontier B hB h8 h92 h96 h916 h918 h919
  apply restore _ [c6] _ h
  intro p hp
  simp at hp
  subst p
  exact mono hB D6C6.cover

#print axioms cover_of_frontier
#print axioms frontier_length
end BB6.Agent6D1SecondLevel86OfParents
