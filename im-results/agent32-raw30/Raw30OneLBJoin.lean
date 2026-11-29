import FastCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLBJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent46CanonicalCut BB6.Agent32FastCut

/-- Exact first-level Raw30 child, before the B1 query. -/
def codes : List Nat := [7,24,11,24,13,6,6,24,24,24,24,24]
def parent : PartialMachine := FAR.fromCodes codes

theorem parent_support : TNFSupport parent 4 := by
  intro s t ht
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a
  all_goals first | (change none = some t at ht; contradiction) | (injection ht with h; subst t; constructor; decide; intro mv h; cases h; decide)

theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide

theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> decide

/-- Seven immediate translated cycles; thirteen canonical residual choices. -/
def cut : Cut := .split 6 (1,true) (byCutMove [
  .unresolved,
  .closed (.cycle 7 7 false (1)),
  .closed (.cycle 7 5 false (1)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 1 7 true (1)),
  .closed (.cycle 4 4 true (2)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 8 3 false (0)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 1 7 true (1)),
  .closed (.cycle 5 2 false (3)),
  .unresolved,
  .unresolved,
  .unresolved])

def frontier := residuals parent 4 cut

def openMoves : List Move := [⟨false,false,0⟩,⟨false,true,0⟩,⟨true,false,0⟩,⟨true,true,0⟩,⟨true,false,2⟩,⟨false,false,3⟩,⟨false,true,3⟩,⟨true,false,3⟩,⟨true,true,3⟩,⟨false,false,4⟩,⟨false,true,4⟩,⟨true,false,4⟩,⟨true,true,4⟩]

def openCodes : List Nat := [0,1,2,3,10,12,13,14,15,16,17,18,19]

def child (c : Nat) : PartialMachine := FAR.fromCodes (codes.set 3 c)

theorem frontier_exact : frontier = openMoves.map (fun mv => ([mv],refine parent (1,true) (some mv))) := rfl

theorem openCodes_exact : openMoves.map moveCode = openCodes := rfl

theorem checked : check 1000 parent 4 cut = true := by decide

theorem child_refine (mv : Move) : child (moveCode mv) = refine parent (1,true) (some mv) :=
  fromCodes_refine codes (by decide) (1,true) mv

/-- Full 1LB closure from exactly thirteen checked child covers, without importing
    the generated proofs into this small assembly module. -/
theorem cover_of_codes (B : Nat) (hB : 1000 ≤ B)
    (hfront : ∀ c ∈ openCodes, ∀ m, compatible (child c) m → WeightedBound B m)
    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by
  rcases BB6.Agent46CanonicalCut.sound 1000 parent 4 cut (by decide) parent_support parent_root parent_nohalt checked m (compatible_quotient parent m hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · change e ∈ frontier at he
    rw [frontier_exact] at he
    rcases List.mem_map.mp he with ⟨mv,hmem,rfl⟩
    apply safe_quotient _ _ m hq
    · exact refine_preserves_firstOne parent (1,true) (some mv) (by decide) parent_root
    · rw [← child_refine]
      apply hfront
      rw [← openCodes_exact]
      exact List.mem_map.mpr ⟨mv,hmem,rfl⟩

#print axioms cover_of_codes
end BB6.Agent32Raw30OneLBJoin
