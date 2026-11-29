import Raw30ZeroLBFourRefine
import Raw30ZeroLBFourAssembly
import Raw30ZeroLARoot

namespace BB6.Agent32Raw30ZeroLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut BB6.Agent32FastCut

/-- The exact Raw30/0LB cut with the accepted ZeroLA Cover installed in
    addition to the six previously accepted child Covers. -/
def parentCutRemainingThree : Cut := .split 6 (1,true) (byCutMove [
  .bounded BB6.Agent32Raw30ZeroLA.parent 2000 BB6.Agent32Raw30ZeroLA.cover,
  .closed (.cycle 7 7 false (1)),
  .closed (.cycle 7 5 false (1)),
  .bounded BB6.Agent32Raw30ZeroLD.parent 1000 BB6.Agent32Raw30ZeroLD.cover,
  .unresolved,
  .unresolved,
  .closed (.cycle 0 7 true (0)),
  .closed (.cycle 1 6 true (1)),
  .closed (.cycle 2 5 true (2)),
  .closed (.cycle 3 4 false (3)),
  .bounded BB6.Agent32Raw30ZeroRE.parent 2000 BB6.Agent32Raw30ZeroRE.cover,
  .bounded BB6.Agent32Raw30ZeroRE.parent 2000 BB6.Agent32Raw30ZeroRE.cover,
  .unresolved,
  .closed (.cycle 8 3 false (0)),
  .bounded BB6.Agent32Raw30OneLC.parent 1000 BB6.Agent32Raw30OneLC.cover,
  .bounded BB6.Agent32Raw30OneLD.parent 1000 BB6.Agent32Raw30OneLD.cover,
  .unresolved,
  .unresolved,
  .closed (.cycle 0 7 true (0)),
  .closed (.cycle 1 6 true (1)),
  .closed (.cycle 2 5 true (2)),
  .bounded BB6.Agent32Raw30OneRD.parent 1000 BB6.Agent32Raw30OneRD.cover,
  .bounded BB6.Agent32Raw30OneRE.parent 2000 BB6.Agent32Raw30OneRE.cover,
  .bounded BB6.Agent32Raw30OneRE.parent 2000 BB6.Agent32Raw30OneRE.cover])

def frontierRemainingThree := residuals parent 4 parentCutRemainingThree

def remainingMovesThree : List Move := [
  ⟨true,false,0⟩,
  ⟨false,false,4⟩,
  ⟨true,false,4⟩]

theorem checked_remaining_three : check 2000 parent 4 parentCutRemainingThree = true := by decide
theorem frontier_exact_remaining_three :
    frontierRemainingThree = remainingMovesThree.map (fun mv => ([mv],refine parent (1,true) (some mv))) := rfl
theorem frontier_count_remaining_three : frontierRemainingThree.length = 3 := by decide
theorem frontier_mass_remaining_three : openMass 7 4 parentCutRemainingThree = 1220703125 := by decide

/-- Exact parent refinement after consuming ZeroLA. Only 1LA, 0LE and 1LE
    remain, at common weighted bound B ≥ 2000. -/
theorem refinement_remaining_three (B : Nat) (hB : 2000 ≤ B)
    (hfront : ∀ e ∈ frontierRemainingThree, ∀ m, compatible e.2 m → WeightedBound B m)
    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by
  rcases BB6.Agent46CanonicalCut.sound 2000 parent 4 parentCutRemainingThree (by decide)
      parent_support parent_root parent_nohalt checked_remaining_three m
      (compatible_quotient parent m hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · apply safe_quotient _ (hfront e he) m hq
    have hall : frontierRemainingThree.all
        (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall e he)

theorem refinement_literal_remaining_three (B : Nat) (hB : 2000 ≤ B)
    (hfront : ∀ mv ∈ remainingMovesThree, ∀ m,
      compatible (refine parent (1,true) (some mv)) m → WeightedBound B m)
    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by
  apply refinement_remaining_three B hB _ m hm
  intro e he m' hm'
  rw [frontier_exact_remaining_three] at he
  rcases List.mem_map.mp he with ⟨mv,hmem,rfl⟩
  exact hfront mv hmem m' hm'

/-- Consume ZeroLA's source-accepted weighted-2000 Cover. -/
theorem cover_of_remaining_three
    (h2 : ∀ m, compatible (FAR.fromCodes [7,24,11,2,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h16 : ∀ m, compatible (FAR.fromCodes [7,24,11,16,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (h18 : ∀ m, compatible (FAR.fromCodes [7,24,11,18,13,4,6,24,24,24,24,24]) m → WeightedBound 2000 m)
    (m : Machine) (hm : compatible parent m) : WeightedBound 2000 m :=
  cover_of_remaining_four BB6.Agent32Raw30ZeroLA.cover h2 h16 h18 m hm

#print axioms cover_of_remaining_three
#print axioms refinement_remaining_three
#print axioms refinement_literal_remaining_three
end BB6.Agent32Raw30ZeroLB
