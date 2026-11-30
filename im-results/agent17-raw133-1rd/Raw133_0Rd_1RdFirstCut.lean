import Raw133_0Rd_1RdBase
import Raw131Adapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent17Raw133_0Rd_1RdFirstCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133_0Rd_1Rd

/-- Entry into the closed D/E state set after three steps, independently of the five other holes. -/
theorem de_nonhalt (mv : Move) (hd : mv.next = 3 ∨ mv.next = 4) :
    Cover NeverHalts (child mv) := by
  apply Cover.leaf
  intro m hm
  apply BB6.Agent46StateClosure.stateCheck_sound (child mv) 216 _ m hm
  rcases mv with ⟨w,r,q⟩
  rcases hd with rfl | rfl <;> cases w <;> cases r <;> decide

/-- The immediate E1 split closes the eight D/E-target branches and the 0LB cycle. -/
def cut : Cut := .split 7 (4,true) (byCutMove [
  .unresolved, .closed (.cycle 8 5 true 2), .unresolved, .state 216,
  .state 216, .unresolved, .unresolved, .unresolved, .unresolved, .state 216,
  .state 216, .unresolved, .unresolved, .unresolved, .unresolved, .state 216,
  .state 216, .unresolved, .unresolved, .unresolved, .unresolved, .state 216,
  .state 216, .unresolved])
theorem checked : check 1000 parent 5 cut = true := by decide

def remainingMoves : List Move := [
  ⟨false,false,0⟩, ⟨false,true,0⟩, ⟨true,false,0⟩, ⟨true,true,0⟩,
  ⟨false,true,1⟩, ⟨true,false,1⟩, ⟨true,true,1⟩,
  ⟨false,false,2⟩, ⟨false,true,2⟩, ⟨true,false,2⟩, ⟨true,true,2⟩,
  ⟨false,false,5⟩, ⟨false,true,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]
theorem exact_frontier : residuals parent 5 cut =
    remainingMoves.map (fun mv => ([mv], child mv)) := by rfl
theorem frontier_mass : openMass 6 5 cut = 146484375 := by decide

theorem cover_from_remaining {T : Nat} (hT : 1000 ≤ T)
    (hrest : ∀ mv ∈ remainingMoves, Cover (WeightedBound T) (child mv)) :
    Cover (WeightedBound T) parent := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000 T parent 5 cut hT (by decide)
    parent_support parent_root parent_nohalt checked _ m
    (compatible_quotient_of_compatible parent m hm)
  intro e he m' hm'
  rw [exact_frontier] at he
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp he
  exact (hrest mv hmv).sound m' hm'
#print axioms de_nonhalt
#print axioms checked
#print axioms exact_frontier
#print axioms frontier_mass
#print axioms cover_from_remaining
end BB6.Agent17Raw133_0Rd_1RdFirstCut
