import F03ThreeGraft
import F03ThirdTransport

namespace BB6.Agent30Raw133F03TwoGraft
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def remainingTables : List PartialMachine :=
  BB6.Agent30Raw133F03ThreeGraft.remainingTables.drop 1

theorem remaining_count : remainingTables.length = 2 := by decide +kernel

theorem cover_of_remaining (hs : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound 1000000) BB6.Agent30Raw133F03.parent := by
  apply BB6.Agent30Raw133F03ThreeGraft.cover_of_remaining
  intro t ht
  change t ∈ BB6.Agent30F03ThirdTransport.parent :: remainingTables at ht
  rcases List.mem_cons.mp ht with h|h
  · subst t
    exact BB6.Agent30F03ThirdTransport.cover 1000000
  · exact hs t h

#print axioms BB6.Agent30F03ThirdCalc.seed_live
#print axioms BB6.Agent30F03ThirdTransport.eval_run
#print axioms BB6.Agent30F03ThirdTransport.never
#print axioms BB6.Agent30F03ThirdTransport.cover
#print axioms remaining_count
#print axioms cover_of_remaining
end BB6.Agent30Raw133F03TwoGraft
