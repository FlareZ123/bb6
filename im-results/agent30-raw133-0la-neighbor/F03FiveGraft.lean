import F03HalfGraft
import F03BinaryReservoir

namespace BB6.Agent30Raw133F03FiveGraft
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def remainingTables : List PartialMachine := [
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, none, some ⟨false,false,2⟩, some ⟨false,false,3⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,false,2⟩, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, none, some ⟨false,false,2⟩, some ⟨false,false,3⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨true,false,2⟩, some ⟨false,false,2⟩, some ⟨false,false,3⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,false,1⟩, some ⟨false,true,3⟩, some ⟨true,false,1⟩, some ⟨true,false,4⟩, some ⟨false,true,1⟩, some ⟨false,false,0⟩, none, some ⟨true,false,1⟩, some ⟨false,false,3⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,3⟩, some ⟨true,false,4⟩, some ⟨true,true,2⟩, some ⟨false,false,0⟩, some ⟨false,true,4⟩, some ⟨true,false,0⟩, some ⟨false,false,3⟩])]

theorem remaining_count : remainingTables.length = 5 := by decide +kernel

theorem cover_of_remaining (hs : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound 1000000) BB6.Agent30Raw133F03.parent := by
  apply BB6.Agent30Raw133F03HalfGraft.cover_of_remaining
  intro t ht
  simp only [BB6.Agent30Raw133F03HalfGraft.remainingTables,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h|h|h|h|h
  · subst t
    exact hs _ (by simp [remainingTables])
  · subst t
    exact hs _ (by simp [remainingTables])
  · subst t
    exact hs _ (by simp [remainingTables])
  · subst t
    exact BB6.Agent30F03Binary.cover 1000000
  · subst t
    exact hs _ (by simp [remainingTables])
  · subst t
    exact hs _ (by simp [remainingTables])

#print axioms remaining_count
#print axioms cover_of_remaining
end BB6.Agent30Raw133F03FiveGraft
