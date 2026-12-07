import Agent10Raw133F17
import F17FourDigit
import F17Radix4
import F17Radix4E1B
import F17Radix4E1L
import F17Radix4E1R
namespace BB6.Agent10Raw133F17Two
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def solved : List PartialMachine := [
  Agent30F17FourDigit.parent false, Agent30F17FourDigit.parent true,
  Agent10F17Radix4.parent, Agent10F17Radix4E1B.parent,
  Agent10F17Radix4E1L.parent, Agent10F17Radix4E1R.parent]
def r0 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,4⟩, some ⟨true,false,4⟩, some ⟨false,true,2⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨false,false,0⟩, some ⟨true,false,5⟩])
def r5 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,false,3⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,5⟩])
def remaining : List PartialMachine := [r0,r5]
theorem fine_exact : Agent10Raw133F17.remainingTables.all
    (fun p => (solved ++ remaining).any (fun t => tableOK p t)) = true := by decide +kernel
theorem fine_reverse : (solved ++ remaining).all
    (fun p => Agent10Raw133F17.remainingTables.any (fun t => tableOK p t)) = true := by decide +kernel
theorem solved_cover : ∀ t ∈ solved, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [solved,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h|h|h|h|h <;> subst t
  · exact Agent30F17FourDigit.cover false _
  · exact Agent30F17FourDigit.cover true _
  · exact Agent10F17Radix4.cover _
  · exact Agent10F17Radix4E1B.cover _
  · exact Agent10F17Radix4E1L.cover _
  · exact Agent10F17Radix4E1R.cover _
theorem cover_of_remaining (hc : ∀ t ∈ remaining, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound 1000000) Agent10Raw133F17.parent := by
  apply Agent10Raw133F17.cover_of_remaining
  intro p hp
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp fine_exact p hp)
  rw [tableOK_sound _ _ he]
  rcases List.mem_append.mp ht with h|h
  · exact solved_cover t h
  · exact hc t h
theorem remaining_count : remaining.length = 2 := by rfl
#print axioms fine_exact
#print axioms fine_reverse
#print axioms cover_of_remaining
#print axioms remaining_count
end BB6.Agent10Raw133F17Two
