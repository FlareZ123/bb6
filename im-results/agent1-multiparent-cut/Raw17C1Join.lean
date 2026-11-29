import Raw17Base
import Raw131Adapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent21Raw17C1Join
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut

/-- The exact two seven-hole descendants of Raw17 under B1=0LC. -/
def afterB1 : PartialMachine := refine BB6.Agent1Raw17.parent (1,true) (some ⟨false,false,2⟩)
def c1rd : PartialMachine := refine afterB1 (2,true) (some ⟨false,true,3⟩)
def c1ld : PartialMachine := refine afterB1 (2,true) (some ⟨true,false,3⟩)
def d0 (p : PartialMachine) (mv : Move) : PartialMachine := refine p (3,false) (some mv)

theorem rd_root : c1rd initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem ld_root : c1ld initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem afterB1_support : TNFSupport afterB1 3 :=
  refine_support BB6.Agent1Raw17.parent (1,true) ⟨false,false,2⟩ 3 3
    BB6.Agent1Raw17.parent_support (by decide) (by decide) (by decide)
theorem rd_support : TNFSupport c1rd 4 :=
  refine_support afterB1 (2,true) ⟨false,true,3⟩ 3 4 afterB1_support
    (by decide) (by decide) (by decide)
theorem ld_support : TNFSupport c1ld 4 :=
  refine_support afterB1 (2,true) ⟨true,false,3⟩ 3 4 afterB1_support
    (by decide) (by decide) (by decide)
theorem rd_nohalt : weightedTNFNoAssignedHalt c1rd :=
  weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _ BB6.Agent1Raw17.parent_nohalt)
theorem ld_nohalt : weightedTNFNoAssignedHalt c1ld :=
  weightedTNFNoAssignedHalt_refine _ _ _
    (weightedTNFNoAssignedHalt_refine _ _ _ BB6.Agent1Raw17.parent_nohalt)

/-- Immediate exact cycles are closed without re-running descendant trees. -/
def rdCut : Cut := .split 5 (3,false) (byCutMove [
  .closed (.cycle 0 10 true (0)),
  .closed (.cycle 2 12 false (2)),
  .closed (.cycle 9 6 false (1)),
  .closed (.cycle 5 1 false (1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 4 12 true (0)),
  .closed (.cycle 6 4 true (2)),
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 3 4 false (1)),
  .unresolved,
  .unresolved,
  .closed (.cycle 5 1 false (1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 4 8 true (0)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved])
def rdMoves : List Move := [⟨false,true,0⟩,⟨true,true,0⟩,⟨true,false,1⟩,⟨true,false,2⟩,⟨true,true,2⟩,⟨false,true,3⟩,⟨true,true,3⟩,⟨false,false,4⟩,⟨false,true,4⟩,⟨true,false,4⟩,⟨true,true,4⟩]
def rdFrontier := residuals c1rd 4 rdCut
theorem rd_checked : check 1000 c1rd 4 rdCut = true := by decide
theorem rd_frontier : rdFrontier = rdMoves.map (fun mv => ([mv], d0 c1rd mv)) := by rfl
theorem rd_count : rdFrontier.length = 11 := by decide
theorem rd_mass : openMass 7 4 rdCut = 3662109375 := by decide

/-- Every still-open immediate child is a precisely named six-hole cylinder. -/
theorem rd_cover_of_children (T : Nat) (hT : 1000 ≤ T)
    (h : ∀ mv ∈ rdMoves, Cover (WeightedBound T) (d0 c1rd mv)) :
    Cover (WeightedBound T) c1rd := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000 T c1rd 4 rdCut hT (by decide)
    rd_support rd_root rd_nohalt rd_checked _ m
    (BB6.Agent1Raw17.compatible_quotient_of_compatible c1rd m hm)
  intro e he m' hm'
  change e ∈ rdFrontier at he
  rw [rd_frontier] at he
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
  exact Cover.sound (h mv hmv) m' hm'

#print axioms rd_checked
#print axioms rd_frontier
#print axioms rd_count
#print axioms rd_mass
#print axioms rd_cover_of_children

/-- Immediate exact cycles are closed without re-running descendant trees. -/
def ldCut : Cut := .split 5 (3,false) (byCutMove [
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 5 1 false (-1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 4 2 false (0)),
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 3 4 false (1)),
  .unresolved,
  .unresolved,
  .closed (.cycle 5 1 false (-1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 3 3 false (1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved])
def ldMoves : List Move := [⟨false,false,0⟩,⟨false,true,0⟩,⟨true,true,0⟩,⟨false,false,1⟩,⟨false,true,1⟩,⟨true,false,1⟩,⟨false,false,2⟩,⟨true,false,2⟩,⟨true,true,2⟩,⟨false,true,3⟩,⟨true,true,3⟩,⟨false,false,4⟩,⟨false,true,4⟩,⟨true,false,4⟩,⟨true,true,4⟩]
def ldFrontier := residuals c1ld 4 ldCut
theorem ld_checked : check 1000 c1ld 4 ldCut = true := by decide
theorem ld_frontier : ldFrontier = ldMoves.map (fun mv => ([mv], d0 c1ld mv)) := by rfl
theorem ld_count : ldFrontier.length = 15 := by decide
theorem ld_mass : openMass 7 4 ldCut = 4638671875 := by decide

/-- Every still-open immediate child is a precisely named six-hole cylinder. -/
theorem ld_cover_of_children (T : Nat) (hT : 1000 ≤ T)
    (h : ∀ mv ∈ ldMoves, Cover (WeightedBound T) (d0 c1ld mv)) :
    Cover (WeightedBound T) c1ld := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000 T c1ld 4 ldCut hT (by decide)
    ld_support ld_root ld_nohalt ld_checked _ m
    (BB6.Agent1Raw17.compatible_quotient_of_compatible c1ld m hm)
  intro e he m' hm'
  change e ∈ ldFrontier at he
  rw [ld_frontier] at he
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp he
  exact Cover.sound (h mv hmv) m' hm'

#print axioms ld_checked
#print axioms ld_frontier
#print axioms ld_count
#print axioms ld_mass
#print axioms ld_cover_of_children

/-- Compose a bank of already checked child Covers with the exact remaining list. -/
def remainingMoves (all done : List Move) : List Move :=
  all.filter (fun mv => decide (mv ∉ done))

theorem bank_complete (p : PartialMachine) (T : Nat) (all done : List Move)
    (known : ∀ mv ∈ done, Cover (WeightedBound T) (d0 p mv))
    (rest : ∀ mv ∈ remainingMoves all done, Cover (WeightedBound T) (d0 p mv)) :
    ∀ mv ∈ all, Cover (WeightedBound T) (d0 p mv) := by
  intro mv hm
  by_cases hd : mv ∈ done
  · exact known mv hd
  · exact rest mv (by simp [remainingMoves, hm, hd])

def rdKnown : List Move := [⟨false,true,3⟩,⟨false,true,4⟩]
def rdRemaining := remainingMoves rdMoves rdKnown
theorem rd_remaining_count : rdRemaining.length = 9 := by decide
theorem rd_remaining_mass : (rdRemaining.map fun mv =>
    (if mv.next.val = 4 then 2 else 1) * 25^6).sum = 2929687500 := by decide

theorem rd_cover_of_bank
    (hRD : Cover (WeightedBound 1000) (d0 c1rd ⟨false,true,3⟩))
    (hRE : Cover (WeightedBound 1000) (d0 c1rd ⟨false,true,4⟩))
    (rest : ∀ mv ∈ rdRemaining, Cover (WeightedBound 1000) (d0 c1rd mv)) :
    Cover (WeightedBound 1000) c1rd := by
  apply rd_cover_of_children 1000 (by decide)
  apply bank_complete c1rd 1000 rdMoves rdKnown _ rest
  intro mv hm
  simp only [rdKnown, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h
  · subst mv; exact hRD
  · subst mv; exact hRE

def ldKnown : List Move := [⟨false,false,2⟩]
def ldRemaining := remainingMoves ldMoves ldKnown
theorem ld_remaining_count : ldRemaining.length = 14 := by decide
theorem ld_remaining_mass : (ldRemaining.map fun mv =>
    (if mv.next.val = 4 then 2 else 1) * 25^6).sum = 4394531250 := by decide

theorem ld_cover_of_bank
    (hLC : Cover (WeightedBound 1000) (d0 c1ld ⟨false,false,2⟩))
    (rest : ∀ mv ∈ ldRemaining, Cover (WeightedBound 1000) (d0 c1ld mv)) :
    Cover (WeightedBound 1000) c1ld := by
  apply ld_cover_of_children 1000 (by decide)
  apply bank_complete c1ld 1000 ldMoves ldKnown _ rest
  intro mv hm
  simp only [ldKnown, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst mv; exact hLC

#print axioms rd_cover_of_bank
#print axioms rd_remaining_count
#print axioms rd_remaining_mass
#print axioms ld_cover_of_bank
#print axioms ld_remaining_count
#print axioms ld_remaining_mass

end BB6.Agent21Raw17C1Join
