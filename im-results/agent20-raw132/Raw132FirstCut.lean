import Raw132Base
import Raw131Adapter

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132.FirstCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def ray (entry period : Nat) (boundary : Int) : Cut :=
  .closed (.cycle entry period true boundary)

def kids : Move → Cut := byCutMove [
  ray 0 5 0, ray 1 4 1, ray 2 3 2, ray 3 2 3, .unresolved, .unresolved,
  ray 0 5 0, ray 1 4 1, ray 2 3 2, ray 3 2 3, ray 4 1 4, .unresolved,
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
  ray 0 5 0, ray 1 4 1, ray 2 3 2, ray 3 2 3, ray 4 1 4, .unresolved]

def parentCut : Cut := .split 4 (4,false) kids

theorem checked : check 1000 parent 5 parentCut = true := by decide

def openMoves : List Move := [
  ⟨true,false,0⟩, ⟨true,false,1⟩, ⟨true,false,2⟩, ⟨true,false,3⟩,
  ⟨false,false,4⟩, ⟨true,false,4⟩,
  ⟨false,false,5⟩, ⟨false,true,5⟩, ⟨true,false,5⟩, ⟨true,true,5⟩]

theorem residuals_eq : residuals parent 5 parentCut =
    openMoves.map (fun mv => ([mv],child mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (child mv)) :
    Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals parent 5 parentCut, ∀ m,
      compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B parent 5 parentCut hB (by omega)
    parent_support parent_root parent_nohalt checked rest m
    (compatible_quotient_of_compatible parent m hm)


theorem child_checked (mv : Move) :
    check 1000 (child mv) (nextCut 5 mv) (kids mv) = true := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;> decide

theorem child_residuals_empty (mv : Move) (h : mv ∉ openMoves) :
    residuals (child mv) (nextCut 5 mv) (kids mv) = [] := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;>
    first | rfl | exact False.elim (h (by decide))

theorem closed_child (mv : Move) (h : mv ∉ openMoves) :
    Cover (WeightedBound 1000) (child mv) := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals (child mv) (nextCut 5 mv) (kids mv),
      ∀ m, compatible e.2 m → WeightedBound 1000 m := by
    intro e he
    rw [child_residuals_empty mv h] at he
    simp at he
  exact bound_of_residuals 1000 1000 (child mv) (nextCut 5 mv) (kids mv)
    (by omega) (by unfold nextCut; omega) (child_support mv) (child_root mv)
    (child_nohalt mv) (child_checked mv) rest m
    (compatible_quotient_of_compatible (child mv) m hm)

#print axioms closed_child

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent20Raw132.FirstCut
