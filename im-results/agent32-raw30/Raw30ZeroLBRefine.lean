import Raw30ZeroLDRoot
namespace BB6.Agent32Raw30ZeroLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut BB6.Agent32FastCut
def codes : List Nat := [7,24,11,24,13,4,6,24,24,24,24,24]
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
def parentCut : Cut := .split 6 (1,true) (byCutMove [
.unresolved,
.closed (.cycle 7 7 false (1)),
.closed (.cycle 7 5 false (1)),
.bounded BB6.Agent32Raw30ZeroLD.parent 1000 BB6.Agent32Raw30ZeroLD.cover,
.unresolved,
.unresolved,
.closed (.cycle 0 7 true (0)),
.closed (.cycle 1 6 true (1)),
.closed (.cycle 2 5 true (2)),
.closed (.cycle 3 4 false (3)),
.unresolved,
.unresolved,
.unresolved,
.closed (.cycle 8 3 false (0)),
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.closed (.cycle 0 7 true (0)),
.closed (.cycle 1 6 true (1)),
.closed (.cycle 2 5 true (2)),
.unresolved,
.unresolved,
.unresolved])
def frontier := residuals parent 4 parentCut
theorem checked : check 1000 parent 4 parentCut = true := by decide
theorem frontier_count : frontier.length = 9 := by decide
theorem frontier_mass : openMass 7 4 parentCut = 3173828125 := by decide
theorem refinement (B : Nat) (hB : 1000 ≤ B)
    (hfront : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound B m)
    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by
  rcases BB6.Agent46CanonicalCut.sound 1000 parent 4 parentCut (by decide) parent_support parent_root parent_nohalt checked m (compatible_quotient parent m hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · apply safe_quotient _ (hfront e he) m hq
    have hall : frontier.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall e he)
#print axioms refinement
end BB6.Agent32Raw30ZeroLB
