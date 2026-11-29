import Raw132FirstCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132.RF
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent50TNFPilot
open BB6.Agent20Raw132

def p : PartialMachine := child ⟨false,true,5⟩
def next (mv : Move) : PartialMachine := refine p (5,false) (some mv)

theorem p_support : TNFSupport p 6 := child_support ⟨false,true,5⟩
theorem p_root : p initialSlot = some (some ⟨true,true,1⟩) := child_root _
theorem p_nohalt : weightedTNFNoAssignedHalt p := child_nohalt _
theorem p_query : BB6.Agent10ZipAudit.zipQueryOK 1000 p 5 (5,false) = true := by decide

theorem next_support (mv : Move) : TNFSupport (next mv) (nextCut 6 mv) := by
  change TNFSupport (next mv) (max 6 (mv.next.val+1))
  exact refine_support p (5,false) mv 6 (max 6 (mv.next.val+1)) p_support
    (Nat.le_max_left _ _)
    (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

theorem next_root (mv : Move) : next mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne p (5,false) (some mv) (by decide) p_root

theorem next_nohalt (mv : Move) : weightedTNFNoAssignedHalt (next mv) :=
  weightedTNFNoAssignedHalt_refine p (5,false) mv p_nohalt

def kids : Move → Cut := byCutMove [
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, .unresolved,
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, FirstCut.ray 5 1 5,
  .unresolved, .unresolved, .unresolved, .unresolved, .unresolved, .unresolved,
  FirstCut.ray 0 6 0, FirstCut.ray 1 5 1, FirstCut.ray 2 4 2, FirstCut.ray 3 3 3, FirstCut.ray 4 2 4, FirstCut.ray 5 1 5]

def tree : Cut := .split 5 (5,false) kids

theorem checked : check 1000 p 6 tree = true := by decide

def openMoves : List Move := [
  ⟨true,false,0⟩, ⟨true,false,1⟩, ⟨true,false,2⟩, ⟨true,false,3⟩,
  ⟨true,false,4⟩, ⟨false,false,5⟩, ⟨true,false,5⟩]

theorem residuals_eq : residuals p 6 tree = openMoves.map (fun mv => ([mv],next mv)) := by rfl

theorem child_checked (mv : Move) : check 1000 (next mv) (nextCut 6 mv) (kids mv) = true := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;> decide

theorem child_residuals_empty (mv : Move) (h : mv ∉ openMoves) :
    residuals (next mv) (nextCut 6 mv) (kids mv) = [] := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases w <;> cases r <;>
    first | rfl | exact False.elim (h (by decide))

theorem closed_child (mv : Move) (h : mv ∉ openMoves) : Cover (WeightedBound 1000) (next mv) := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals (next mv) (nextCut 6 mv) (kids mv),
      ∀ m, compatible e.2 m → WeightedBound 1000 m := by
    intro e he
    rw [child_residuals_empty mv h] at he
    simp at he
  exact bound_of_residuals 1000 1000 (next mv) (nextCut 6 mv) (kids mv)
    (by omega) (by unfold nextCut; omega) (next_support mv) (next_root mv)
    (next_nohalt mv) (child_checked mv) rest m
    (compatible_quotient_of_compatible (next mv) m hm)

theorem cover_of_children (B : Nat) (hB : 1000 ≤ B)
    (h : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  have rest : ∀ e ∈ residuals p 6 tree, ∀ m, compatible e.2 m → WeightedBound B m := by
    intro e he m hm
    rw [residuals_eq] at he
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp he
    exact (h mv hmv).sound m hm
  exact bound_of_residuals 1000 B p 6 tree hB (by omega) p_support p_root p_nohalt checked rest m
    (compatible_quotient_of_compatible p m hm)

/-- Exact parent interface in which the E0=0RF branch is replaced by its seven open F0 moves. -/
theorem root_cover (B : Nat) (hB : 1000 ≤ B)
    (hE : ∀ mv ∈ FirstCut.openMoves, mv ≠ ⟨false,true,5⟩ → Cover (WeightedBound B) (child mv))
    (hF : ∀ mv ∈ openMoves, Cover (WeightedBound B) (next mv)) : Cover (WeightedBound B) parent := by
  apply FirstCut.cover_of_children B hB
  intro mv hmv
  by_cases heq : mv = ⟨false,true,5⟩
  · subst mv; exact cover_of_children B hB hF
  · exact hE mv hmv heq

#print axioms checked
#print axioms residuals_eq
#print axioms closed_child
#print axioms cover_of_children
#print axioms root_cover
end BB6.Agent20Raw132.RF
