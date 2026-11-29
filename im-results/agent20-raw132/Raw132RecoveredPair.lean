import Raw132RF
import Raw132RFLELFRoot
import Raw132RFLCRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132.RecoveredPair
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot
open BB6.Agent20Raw132

/-- Insert the checked 1LF leaf into the seven difficult F1 alternatives. -/
def leKids : Move → Cut := byCutMove [
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4,
  .unresolved,
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4, FirstCut.ray 6 3 4,
  .unresolved, .unresolved, .unresolved, .unresolved, FirstCut.ray 6 2 4,
  .bounded BB6.Agent20Raw132RFLELF.parent 3000 BB6.Agent20Raw132RFLELF.cover,
  FirstCut.ray 0 8 0, FirstCut.ray 1 7 1, FirstCut.ray 2 6 2, FirstCut.ray 3 5 3, FirstCut.ray 4 4 4,
  .unresolved]

def leTree : Cut := .split 7 (5,true) leKids

/-- Consume F0=1LC and refine F0=1LE by its exact F1 query. -/
def rfKids : Move → Cut := byCutMove [
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, .unresolved,
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, FirstCut.ray 5 1 5,
  .unresolved, .unresolved,
  .bounded BB6.Agent20Raw132RFLC.parent 3000 BB6.Agent20Raw132RFLC.cover,
  .unresolved, leTree, .unresolved,
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, FirstCut.ray 5 1 5]

def tree : Cut := .split 5 (5,false) rfKids

theorem checked : check 3000 RF.p 6 tree = true := by decide

def frontier := residuals RF.p 6 tree

theorem frontier_length : frontier.length = 11 := by decide

theorem cover_of_frontier (B : Nat) (hB : 3000 ≤ B)
    (h : ∀ e ∈ frontier, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) RF.p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals RF.p 6 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    exact (h e he).sound m hm
  exact bound_of_residuals 3000 B RF.p 6 tree hB (by omega) RF.p_support RF.p_root RF.p_nohalt checked rest m
    (compatible_quotient_of_compatible RF.p m hm)

/-- Global Raw132 parent from nine other E0 children and this refined RF frontier. -/
theorem root_cover (B : Nat) (hB : 3000 ≤ B)
    (hE : ∀ mv ∈ FirstCut.openMoves, mv ≠ ⟨false,true,5⟩ → Cover (WeightedBound B) (child mv))
    (hF : ∀ e ∈ frontier, Cover (WeightedBound B) e.2) : Cover (WeightedBound B) parent := by
  apply FirstCut.cover_of_children B (by omega)
  intro mv hm
  by_cases he : mv = ⟨false,true,5⟩
  · subst mv
    exact cover_of_frontier B hB hF
  · exact hE mv hm he

#print axioms checked
#print axioms frontier_length
#print axioms cover_of_frontier
#print axioms root_cover
end BB6.Agent20Raw132.RecoveredPair
