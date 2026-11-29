import Raw132RF
import Raw132RFLELDRoot
import Raw132RFLELARoot
import Raw132RFLELCRoot
import Raw132RFLERFRoot
import Raw132RFLELBRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132.RFLE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot
open BB6.Agent20Raw132

def p : PartialMachine := RF.next ⟨true,false,4⟩
def next (mv : Move) : PartialMachine := refine p (5,true) (some mv)

theorem p_support : TNFSupport p 6 := RF.next_support ⟨true,false,4⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := RF.next_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := RF.next_nohalt _

def kids : Move → Cut := byCutMove [
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4,
  .unresolved,
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4, FirstCut.ray 6 3 4,
  .bounded BB6.Agent20Raw132RFLELA.parent 3000 BB6.Agent20Raw132RFLELA.cover,
  .bounded BB6.Agent20Raw132RFLELB.parent 3000 BB6.Agent20Raw132RFLELB.cover,
  .bounded BB6.Agent20Raw132RFLELC.parent 3000 BB6.Agent20Raw132RFLELC.cover,
  .bounded BB6.Agent20Raw132RFLELD.parent 3000 BB6.Agent20Raw132RFLELD.cover,
  FirstCut.ray 6 2 4, .unresolved,
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4,
  .bounded BB6.Agent20Raw132RFLERF.parent 3000 BB6.Agent20Raw132RFLERF.cover]

def tree : Cut := .split 7 (5,true) kids

theorem checked : check 3000 p 6 tree = true := by decide

def openMoves : List Move := [⟨false,false,5⟩, ⟨true,false,5⟩]

theorem residuals_eq : residuals p 6 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 3000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 6 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 3000 B p 6 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent20Raw132.RFLE
