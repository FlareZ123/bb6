import F03FiveGraft
import F03PairTransport

namespace BB6.Agent30Raw133F03ThreeGraft
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def remainingTables : List PartialMachine :=
  BB6.Agent30Raw133F03FiveGraft.remainingTables.drop 2

theorem remaining_count : remainingTables.length = 3 := by decide +kernel

theorem cover_of_remaining (hs : ∀ t ∈ remainingTables, Cover (WeightedBound 1000000) t) :
    Cover (WeightedBound 1000000) BB6.Agent30Raw133F03.parent := by
  apply BB6.Agent30Raw133F03FiveGraft.cover_of_remaining
  intro t ht
  simp only [BB6.Agent30Raw133F03FiveGraft.remainingTables,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h|h|h|h
  · subst t
    exact BB6.Agent30F03Transport.cover false 1000000
  · subst t
    exact BB6.Agent30F03Transport.cover true 1000000
  · subst t
    exact hs _ (by simp [remainingTables,BB6.Agent30Raw133F03FiveGraft.remainingTables])
  · subst t
    exact hs _ (by simp [remainingTables,BB6.Agent30Raw133F03FiveGraft.remainingTables])
  · subst t
    exact hs _ (by simp [remainingTables,BB6.Agent30Raw133F03FiveGraft.remainingTables])

#print axioms BB6.Agent30F03Segment.seed_live
#print axioms BB6.Agent30F03Transport.eval_run
#print axioms BB6.Agent30F03Transport.never
#print axioms BB6.Agent30F03Transport.cover
#print axioms remaining_count
#print axioms cover_of_remaining
end BB6.Agent30Raw133F03ThreeGraft
