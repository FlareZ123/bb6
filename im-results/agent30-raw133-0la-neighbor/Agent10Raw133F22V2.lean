import Agent10Raw133F22
import F22TernaryCarryProof
import F22FiveBitCounterProof
import F22TwoBitCounterProof
import F22ShiftedTernaryProof
import F22P58GrowthProof
import F22P97GrowthProof
import F22P132GrowthProof
import F22Hard67
import F22Hard114

namespace BB6.Agent10Raw133F22V2
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def solved : List PartialMachine := [
  BB6.Agent10F22Ternary.p25,
  BB6.Agent10F22Ternary.p28,
  BB6.Agent10F22Ternary.p30,
  BB6.Agent10F22FiveBit.p31,
  BB6.Agent10F22FiveBit.p32,
  BB6.Agent10F22FiveBit.p35,
  BB6.Agent10F22TwoBit.p26,
  BB6.Agent10F22TwoBit.p27,
  BB6.Agent10F22TwoBit.p29,
  BB6.Agent10F22Shifted.p33,
  BB6.Agent10F22Shifted.p36,
  BB6.Agent10F22Shifted.p46,
  BB6.Agent10F22P58.parent,
  BB6.Agent10F22P97.parent,
  BB6.Agent10F22P132.parent,
  BB6.Agent10F22Hard67.parent,
  BB6.Agent10F22Hard114.parent]

def outstanding : List PartialMachine := [
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨false,true,4⟩, some ⟨false,false,2⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨true,false,2⟩, some ⟨false,false,2⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨false,true,5⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨false,true,3⟩, some ⟨true,false,4⟩, some ⟨false,true,5⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,0⟩, some ⟨false,true,3⟩, some ⟨false,true,5⟩, some ⟨true,false,4⟩, some ⟨true,true,1⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,5⟩, some ⟨true,false,4⟩, some ⟨false,true,3⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,5⟩, some ⟨true,false,4⟩, some ⟨true,false,5⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨false,true,1⟩, some ⟨false,true,3⟩, some ⟨false,true,5⟩, some ⟨true,false,4⟩, some ⟨true,true,1⟩, some ⟨false,false,0⟩, none, some ⟨true,false,0⟩, some ⟨true,true,4⟩]),
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, some ⟨false,true,0⟩, some ⟨false,false,0⟩, some ⟨false,true,2⟩, some ⟨true,false,4⟩, some ⟨true,true,4⟩])]

theorem outstanding_count : outstanding.length = 9 := by decide +kernel

theorem frontier_partition :
    Agent10Raw133F22.remainingTables.all
      (fun t => (solved ++ outstanding).any (fun u => tableOK t u)) = true := by decide +kernel

theorem frontier_reverse :
    (solved ++ outstanding).all
      (fun t => Agent10Raw133F22.remainingTables.any (fun u => tableOK t u)) = true := by decide +kernel

theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst t
    exact BB6.Agent10F22Ternary.p25_cover _
  · subst t
    exact BB6.Agent10F22Ternary.p28_cover _
  · subst t
    exact BB6.Agent10F22Ternary.p30_cover _
  · subst t
    exact BB6.Agent10F22FiveBit.p31_cover _
  · subst t
    exact BB6.Agent10F22FiveBit.p32_cover _
  · subst t
    exact BB6.Agent10F22FiveBit.p35_cover _
  · subst t
    exact BB6.Agent10F22TwoBit.p26_cover _
  · subst t
    exact BB6.Agent10F22TwoBit.p27_cover _
  · subst t
    exact BB6.Agent10F22TwoBit.p29_cover _
  · subst t
    exact BB6.Agent10F22Shifted.p33_cover _
  · subst t
    exact BB6.Agent10F22Shifted.p36_cover _
  · subst t
    exact BB6.Agent10F22Shifted.p46_cover _
  · subst t
    exact BB6.Agent10F22P58.cover _
  · subst t
    exact BB6.Agent10F22P97.cover _
  · subst t
    exact BB6.Agent10F22P132.cover _
  · subst t
    exact BB6.Agent10F22Hard67.cover _
  · subst t
    exact BB6.Agent10F22Hard114.cover _

theorem cover_of_remaining
    (hs : ∀ t ∈ outstanding, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound 1000000) Agent10Raw133F22.parent := by
  apply Agent10Raw133F22.cover_of_remaining
  intro t ht
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp frontier_partition t ht)
  rw [tableOK_sound _ _ he]
  rcases List.mem_append.mp hu with h | h
  · exact solved_cover u h
  · exact hs u h

#print axioms outstanding_count
#print axioms frontier_partition
#print axioms frontier_reverse
#print axioms solved_cover
#print axioms cover_of_remaining
end BB6.Agent10Raw133F22V2
