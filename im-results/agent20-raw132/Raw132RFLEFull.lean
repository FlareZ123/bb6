import Raw132RF
import Raw132RFLELARoot
import Raw132RFLELBRoot
import Raw132RFLELCRoot
import Raw132RFLELDRoot
import Raw132RFLE0LFRoot
import Raw132RFLELFRoot
import Raw132RFLERFRoot
import Raw132RFLCRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132.RFLEFull
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot
open BB6.Agent20Raw132

def p : PartialMachine := RF.next ⟨true,false,4⟩

def leKids : Move → Cut := byCutMove [
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4,
  .bounded BB6.Agent20Raw132RFLE0LF.parent 3000 BB6.Agent20Raw132RFLE0LF.cover,
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4, FirstCut.ray 6 3 4,
  .bounded BB6.Agent20Raw132RFLELA.parent 3000 BB6.Agent20Raw132RFLELA.cover,
  .bounded BB6.Agent20Raw132RFLELB.parent 3000 BB6.Agent20Raw132RFLELB.cover,
  .bounded BB6.Agent20Raw132RFLELC.parent 3000 BB6.Agent20Raw132RFLELC.cover,
  .bounded BB6.Agent20Raw132RFLELD.parent 3000 BB6.Agent20Raw132RFLELD.cover,
  FirstCut.ray 6 2 4,
  .bounded BB6.Agent20Raw132RFLELF.parent 3000 BB6.Agent20Raw132RFLELF.cover,
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4,
  .bounded BB6.Agent20Raw132RFLERF.parent 3000 BB6.Agent20Raw132RFLERF.cover]


def leTree : Cut := .split 7 (5,true) leKids

theorem le_checked : check 3000 p 6 leTree = true := by decide

theorem le_residuals_empty : residuals p 6 leTree = [] := by rfl

/-- All 25^6 literal completions of E0=0RF/F0=1LE. -/
theorem le_cover : Cover (WeightedBound 3000) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 6 leTree, ∀ m, compatible e.2 m → WeightedBound 3000 m := by
    intro e he
    rw [le_residuals_empty] at he
    simp at he
  exact bound_of_residuals 3000 3000 p 6 leTree (by omega) (by omega)
    (RF.next_support ⟨true,false,4⟩) (RF.next_root _) (RF.next_nohalt _)
    le_checked rest m (compatible_quotient_of_compatible p m hm)

/-- The two whole F0 children are consumed, with the other five kept explicit. -/
def rfKids : Move → Cut := byCutMove [
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, .unresolved,
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, FirstCut.ray 5 1 5,
  .unresolved, .unresolved,
  .bounded BB6.Agent20Raw132RFLC.parent 3000 BB6.Agent20Raw132RFLC.cover,
  .unresolved, .bounded p 3000 le_cover.sound, .unresolved,
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, FirstCut.ray 5 1 5]

def rfTree : Cut := .split 5 (5,false) rfKids

theorem rf_checked : check 3000 RF.p 6 rfTree = true := by decide

def frontier := residuals RF.p 6 rfTree

def remainingMoves : List Move :=
  [⟨true,false,0⟩, ⟨true,false,1⟩, ⟨true,false,3⟩, ⟨false,false,5⟩, ⟨true,false,5⟩]

theorem frontier_eq : frontier = remainingMoves.map (fun mv => ([mv], RF.next mv)) := by rfl

theorem frontier_length : frontier.length = 5 := by decide

theorem rf_cover_of_five (B : Nat) (hB : 3000 ≤ B)
    (h : ∀ mv ∈ remainingMoves, Cover (WeightedBound B) (RF.next mv)) :
    Cover (WeightedBound B) RF.p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals RF.p 6 rfTree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    change e ∈ frontier at he
    rw [frontier_eq] at he
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 3000 B RF.p 6 rfTree hB (by omega) RF.p_support RF.p_root RF.p_nohalt
    rf_checked rest m (compatible_quotient_of_compatible RF.p m hm)

theorem root_cover_of_fourteen (B : Nat) (hB : 3000 ≤ B)
    (hE : ∀ mv ∈ FirstCut.openMoves, mv ≠ ⟨false,true,5⟩ → Cover (WeightedBound B) (child mv))
    (hF : ∀ mv ∈ remainingMoves, Cover (WeightedBound B) (RF.next mv)) :
    Cover (WeightedBound B) parent := by
  apply FirstCut.cover_of_children B (by omega)
  intro mv hm
  by_cases he : mv = ⟨false,true,5⟩
  · subst mv
    exact rf_cover_of_five B hB hF
  · exact hE mv hm he

#print axioms le_checked
#print axioms le_residuals_empty
#print axioms le_cover
#print axioms rf_checked
#print axioms frontier_eq
#print axioms frontier_length
#print axioms rf_cover_of_five
#print axioms root_cover_of_fourteen
end BB6.Agent20Raw132.RFLEFull
