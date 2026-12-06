import F03TwoGraft
import F03LastE1Sweep

namespace BB6.Agent30Raw133F03OneGraft
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def remainingTable : PartialMachine :=
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,true,2⟩, some ⟨false,false,0⟩, some ⟨false,true,4⟩, some ⟨true,false,0⟩, some ⟨false,false,3⟩])

theorem exact_roster :
    BB6.Agent30Raw133F03TwoGraft.remainingTables =
      [BB6.Agent30F03LastE1.parent, remainingTable] := by decide +kernel

theorem cover_of_remaining (hs : Cover (WeightedBound 1000000) remainingTable) :
    Cover (WeightedBound 1000000) BB6.Agent30Raw133F03.parent := by
  apply BB6.Agent30Raw133F03TwoGraft.cover_of_remaining
  intro t ht
  rw [exact_roster] at ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with h | h
  · subst t
    exact BB6.Agent30F03LastE1.cover 1000000
  · subst t
    exact hs

#print axioms BB6.Agent30F03LastE1.growth
#print axioms BB6.Agent30F03LastE1.first
#print axioms BB6.Agent30F03LastE1.never
#print axioms BB6.Agent30F03LastE1.cover
#print axioms exact_roster
#print axioms cover_of_remaining
end BB6.Agent30Raw133F03OneGraft
