import HardRootChecks
import Raw133Base
import Raw131Adapter

namespace BB6.Agent10Raw133F23
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none,
  some ⟨false,true,3⟩, none, some ⟨true,false,4⟩, none,
  some ⟨false,false,0⟩, none, none, some ⟨true,true,5⟩])
def child (mv : Move) : PartialMachine := refine parent (5,false) (some mv)

def parentCut (h : ∀ mv : Move, Cover (WeightedBound 60000000) (child mv)) : Cut :=
  .split 7 (5,false) (fun mv => .bounded (child mv) 60000000 (fun m hm => (h mv).sound m hm))

theorem parent_checked (h : ∀ mv : Move, Cover (WeightedBound 60000000) (child mv)) :
    check 60000000 parent 6 (parentCut h) = true := by rfl

theorem frontier_empty (h : ∀ mv : Move, Cover (WeightedBound 60000000) (child mv)) :
    residuals parent 6 (parentCut h) = [] := by rfl

theorem parent_cover_of_children
    (h : ∀ mv : Move, Cover (WeightedBound 60000000) (child mv)) :
    Cover (WeightedBound 60000000) parent := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 60000000 60000000 parent 6 (parentCut h) (by omega) (by omega)
    (support6 parent) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel))
    (parent_checked h)
  · intro e he m' hm'
    rw [frontier_empty h] at he
    contradiction
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm
#print axioms parent_cover_of_children
end BB6.Agent10Raw133F23
