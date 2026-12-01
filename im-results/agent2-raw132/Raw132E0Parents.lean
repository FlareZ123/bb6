import Raw132FirstCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132E0LAParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨true,false,0⟩
def next (mv : Move) : PartialMachine := refine p (1,true) (some mv)

theorem p_support : TNFSupport p 5 := child_support ⟨true,false,0⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _

def kids : Move → Cut := byCutMove [
  .unresolved, .closed (.cycle 1 7 true 1), .unresolved, .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 7 true 0), .closed (.cycle 1 6 true 1), .closed (.cycle 2 5 true 2), .closed (.cycle 3 4 true 3), .closed (.cycle 5 3 true 3), .unresolved,
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 7 true 0), .closed (.cycle 1 6 true 1), .closed (.cycle 2 5 true 2), .closed (.cycle 3 4 true 3), .unresolved, .unresolved]

def tree : Cut := .split 6 (1,true) kids
theorem checked : check 1000 p 5 tree = true := by decide

def openMoves : List Move := [⟨false,false,0⟩,⟨true,false,0⟩,⟨true,false,1⟩,⟨false,false,2⟩,⟨true,false,2⟩,⟨false,false,3⟩,⟨true,false,3⟩,⟨false,false,4⟩,⟨true,false,4⟩,⟨true,true,4⟩,⟨false,false,5⟩,⟨false,true,5⟩,⟨true,false,5⟩,⟨true,true,5⟩]

theorem residuals_eq : residuals p 5 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 5 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 5 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent2Raw132E0LAParent

namespace BB6.Agent2Raw132E0LBParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨true,false,1⟩
def next (mv : Move) : PartialMachine := refine p (2,true) (some mv)

theorem p_support : TNFSupport p 5 := child_support ⟨true,false,1⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _

def kids : Move → Cut := byCutMove [
  .unresolved, .unresolved, .closed (.cycle 2 6 true 2), .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 7 true 0), .closed (.cycle 1 6 true 1), .closed (.cycle 2 5 true 2), .closed (.cycle 3 4 true 3), .closed (.cycle 5 3 true 3), .unresolved,
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 7 true 0), .closed (.cycle 1 6 true 1), .closed (.cycle 2 5 true 2), .closed (.cycle 3 4 true 3), .unresolved, .unresolved]

def tree : Cut := .split 6 (2,true) kids
theorem checked : check 1000 p 5 tree = true := by decide

def openMoves : List Move := [⟨false,false,0⟩,⟨true,false,0⟩,⟨false,false,1⟩,⟨true,false,1⟩,⟨true,false,2⟩,⟨false,false,3⟩,⟨true,false,3⟩,⟨false,false,4⟩,⟨true,false,4⟩,⟨true,true,4⟩,⟨false,false,5⟩,⟨false,true,5⟩,⟨true,false,5⟩,⟨true,true,5⟩]

theorem residuals_eq : residuals p 5 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 5 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 5 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent2Raw132E0LBParent

namespace BB6.Agent2Raw132E0LCParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨true,false,2⟩
def next (mv : Move) : PartialMachine := refine p (3,true) (some mv)

theorem p_support : TNFSupport p 5 := child_support ⟨true,false,2⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _

def kids : Move → Cut := byCutMove [
  .closed (.cycle 0 7 true 0), .closed (.cycle 1 6 true 1), .closed (.cycle 2 5 true 2), .closed (.cycle 3 4 true 3), .unresolved, .unresolved,
  .closed (.cycle 0 7 true 0), .closed (.cycle 1 6 true 1), .closed (.cycle 2 5 true 2), .closed (.cycle 3 4 true 3), .closed (.cycle 5 3 true 3), .unresolved,
  .unresolved, .unresolved, .closed (.cycle 5 2 true 3), .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 7 true 0), .closed (.cycle 1 6 true 1), .closed (.cycle 2 5 true 2), .closed (.cycle 3 4 true 3), .unresolved, .unresolved]

def tree : Cut := .split 6 (3,true) kids
theorem checked : check 1000 p 5 tree = true := by decide

def openMoves : List Move := [⟨true,false,0⟩,⟨true,false,1⟩,⟨true,false,3⟩,⟨false,false,4⟩,⟨true,false,4⟩,⟨true,true,4⟩,⟨false,false,5⟩,⟨false,true,5⟩,⟨true,false,5⟩,⟨true,true,5⟩]

theorem residuals_eq : residuals p 5 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 5 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 5 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

theorem eq_0RF : next ⟨false,true,5⟩ = FAR.fromCodes [7,24,11,24,13,24,17,21,10,24,24,24] := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent2Raw132E0LCParent

namespace BB6.Agent2Raw132E00LEParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨false,false,4⟩
def next (mv : Move) : PartialMachine := refine p (4,true) (some mv)

theorem p_support : TNFSupport p 5 := child_support ⟨false,false,4⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _

def kids : Move → Cut := byCutMove [
  .unresolved, .unresolved, .unresolved, .unresolved, .closed (.cycle 9 1 false (-1)), .unresolved,
  .closed (.cycle 0 8 true 0), .closed (.cycle 1 7 true 1), .closed (.cycle 17 1 false 3), .closed (.cycle 14 1 false 2), .closed (.cycle 11 1 false 1), .unresolved,
  .unresolved, .unresolved, .unresolved, .unresolved, .closed (.cycle 9 1 false (-1)), .unresolved,
  .closed (.cycle 0 8 true 0), .closed (.cycle 1 7 true 1), .closed (.cycle 4 6 false 4), .closed (.cycle 5 4 false 3), .closed (.cycle 6 2 false 2), .unresolved]

def tree : Cut := .split 7 (4,true) kids
theorem checked : check 1000 p 5 tree = true := by decide

def openMoves : List Move := [⟨false,false,0⟩,⟨true,false,0⟩,⟨false,false,1⟩,⟨true,false,1⟩,⟨false,false,2⟩,⟨true,false,2⟩,⟨false,false,3⟩,⟨true,false,3⟩,⟨false,false,5⟩,⟨false,true,5⟩,⟨true,false,5⟩,⟨true,true,5⟩]

theorem residuals_eq : residuals p 5 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 5 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 5 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent2Raw132E00LEParent

namespace BB6.Agent2Raw132E00LFParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨false,false,5⟩
def next (mv : Move) : PartialMachine := refine p (5,false) (some mv)

theorem p_support : TNFSupport p 6 := child_support ⟨false,false,5⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _

def kids : Move → Cut := byCutMove [
  .closed (.cycle 0 6 true 0), .closed (.cycle 1 5 true 1), .closed (.cycle 2 4 true 2), .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 6 true 0), .closed (.cycle 1 5 true 1), .closed (.cycle 2 4 true 2), .closed (.cycle 3 3 true 3), .closed (.cycle 4 2 false 4), .closed (.cycle 5 1 true 3),
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 6 true 0), .closed (.cycle 1 5 true 1), .closed (.cycle 2 4 true 2), .closed (.cycle 3 3 true 3), .unresolved, .closed (.cycle 5 1 true 3)]

def tree : Cut := .split 5 (5,false) kids
theorem checked : check 1000 p 6 tree = true := by decide

def openMoves : List Move := [⟨true,false,0⟩,⟨true,false,1⟩,⟨true,false,2⟩,⟨false,false,3⟩,⟨true,false,3⟩,⟨false,false,4⟩,⟨true,false,4⟩,⟨true,true,4⟩,⟨false,false,5⟩,⟨true,false,5⟩]

theorem residuals_eq : residuals p 6 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 6 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 6 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent2Raw132E00LFParent

namespace BB6.Agent2Raw132E01RFParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨true,true,5⟩
def next (mv : Move) : PartialMachine := refine p (5,false) (some mv)

theorem p_support : TNFSupport p 6 := child_support ⟨true,true,5⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _

def kids : Move → Cut := byCutMove [
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 6 true 0), .closed (.cycle 1 5 true 1), .closed (.cycle 2 4 true 2), .closed (.cycle 3 3 true 3), .closed (.cycle 4 2 true 4), .closed (.cycle 5 1 true 5),
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
  .closed (.cycle 0 6 true 0), .closed (.cycle 1 5 true 1), .closed (.cycle 2 4 true 2), .closed (.cycle 3 3 true 3), .closed (.cycle 4 2 true 4), .closed (.cycle 5 1 true 5)]

def tree : Cut := .split 5 (5,false) kids
theorem checked : check 1000 p 6 tree = true := by decide

def openMoves : List Move := [⟨false,false,0⟩,⟨true,false,0⟩,⟨false,false,1⟩,⟨true,false,1⟩,⟨false,false,2⟩,⟨true,false,2⟩,⟨false,false,3⟩,⟨true,false,3⟩,⟨false,false,4⟩,⟨true,false,4⟩,⟨false,false,5⟩,⟨true,false,5⟩]

theorem residuals_eq : residuals p 6 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 6 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 6 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

#print axioms checked
#print axioms residuals_eq
#print axioms cover_of_children
end BB6.Agent2Raw132E01RFParent

