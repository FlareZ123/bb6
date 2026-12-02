import FastCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREJoin
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot
open BB6.Agent46CanonicalCut BB6.Agent32FastCut

/-- Exact first-level Raw30 child, before the E0 query. -/
def codes : List Nat := [7,24,11,24,13,17,6,24,24,24,24,24]
def parent : PartialMachine := FAR.fromCodes codes

theorem parent_support : TNFSupport parent 5 := by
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

/-- Thirteen immediate translated cycles; eleven canonical residual choices. -/
def cut : Cut := .split 6 (4,false) (byCutMove [
  .closed (.cycle 0 7 true (0)),
  .closed (.cycle 1 6 true (1)),
  .closed (.cycle 2 5 true (2)),
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 0 7 true (0)),
  .closed (.cycle 1 6 true (1)),
  .closed (.cycle 2 5 true (2)),
  .closed (.cycle 4 4 true (2)),
  .closed (.cycle 6 1 true (4)),
  .unresolved,
  .unresolved,
  .closed (.cycle 4 3 true (2)),
  .unresolved,
  .unresolved,
  .unresolved,
  .unresolved,
  .closed (.cycle 0 7 true (0)),
  .closed (.cycle 1 6 true (1)),
  .closed (.cycle 2 5 true (2)),
  .unresolved,
  .closed (.cycle 6 1 true (4)),
  .unresolved])

def frontier := residuals parent 5 cut

def openMoves : List Move := [⟨true,false,0⟩,⟨true,false,2⟩,⟨false,false,3⟩,⟨true,false,3⟩,⟨true,true,3⟩,⟨false,false,4⟩,⟨true,false,4⟩,⟨false,false,5⟩,⟨false,true,5⟩,⟨true,false,5⟩,⟨true,true,5⟩]

def openCodes : List Nat := [2,10,12,14,15,16,18,20,21,22,23]

def child (c : Nat) : PartialMachine := FAR.fromCodes (codes.set 8 c)

theorem frontier_exact : frontier = openMoves.map (fun mv => ([mv],refine parent (4,false) (some mv))) := rfl

theorem frontier_count : frontier.length = 11 := by decide
theorem frontier_mass : openMass 7 5 cut = 2685546875 := by decide
theorem openCodes_exact : openMoves.map moveCode = openCodes := rfl

theorem checked : check 1000 parent 5 cut = true := by decide

theorem child_refine (mv : Move) : child (moveCode mv) = refine parent (4,false) (some mv) :=
  fromCodes_refine codes (by decide) (4,false) mv

/-- Full 0RE closure from exactly eleven checked child covers, without importing
    the generated proofs into this small assembly module. -/
theorem cover_of_codes (B : Nat) (hB : 1000 ≤ B)
    (hfront : ∀ c ∈ openCodes, ∀ m, compatible (child c) m → WeightedBound B m)
    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by
  rcases BB6.Agent46CanonicalCut.sound 1000 parent 5 cut (by decide) parent_support parent_root parent_nohalt checked m (compatible_quotient parent m hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · change e ∈ frontier at he
    rw [frontier_exact] at he
    rcases List.mem_map.mp he with ⟨mv,hmem,rfl⟩
    apply safe_quotient _ _ m hq
    · exact refine_preserves_firstOne parent (4,false) (some mv) (by decide) parent_root
    · rw [← child_refine]
      apply hfront
      rw [← openCodes_exact]
      exact List.mem_map.mpr ⟨mv,hmem,rfl⟩

#print axioms cover_of_codes
end BB6.Agent32Raw30ZeroREJoin
