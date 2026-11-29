import Raw30ZeroLBThreeRefine
import Raw30OneRDRoot
import Raw30ZeroRERoot
import Raw30OneRERoot

namespace BB6.Agent32Raw30ZeroLB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent46CanonicalCut BB6.Agent32FastCut

/-- The exact seven-child Raw30/0LB cut, with the accepted 1RD, 0RE and 1RE
    child Covers installed as bounded terminals. Fresh-state twins are both
    discharged by the same canonical child Cover. -/
def parentCutFour : Cut := .split 6 (1,true) (byCutMove [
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

def frontierFour := residuals parent 4 parentCutFour

def remainingMovesFour : List Move := [
  ⟨false,false,0⟩,
  ⟨true,false,0⟩,
  ⟨false,false,4⟩,
  ⟨true,false,4⟩]

theorem checked_four : check 2000 parent 4 parentCutFour = true := by decide
theorem frontier_exact_four :
    frontierFour = remainingMovesFour.map (fun mv => ([mv],refine parent (1,true) (some mv))) := rfl
theorem frontier_count_four : frontierFour.length = 4 := by decide
theorem frontier_mass_four : openMass 7 4 parentCutFour = 1464843750 := by decide

/-- Exact parent refinement after consuming the three accepted residual child
    Covers. Only 0LA, 1LA, 0LE and 1LE remain, at common weighted bound B≥2000. -/
theorem refinement_four (B : Nat) (hB : 2000 ≤ B)
    (hfront : ∀ e ∈ frontierFour, ∀ m, compatible e.2 m → WeightedBound B m)
    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by
  rcases BB6.Agent46CanonicalCut.sound 2000 parent 4 parentCutFour (by decide)
      parent_support parent_root parent_nohalt checked_four m
      (compatible_quotient parent m hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · apply safe_quotient _ (hfront e he) m hq
    have hall : frontierFour.all
        (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall e he)

theorem refinement_literal_four (B : Nat) (hB : 2000 ≤ B)
    (hfront : ∀ mv ∈ remainingMovesFour, ∀ m,
      compatible (refine parent (1,true) (some mv)) m → WeightedBound B m)
    (m : Machine) (hm : compatible parent m) : WeightedBound B m := by
  apply refinement_four B hB _ m hm
  intro e he m' hm'
  rw [frontier_exact_four] at he
  rcases List.mem_map.mp he with ⟨mv,hmem,rfl⟩
  exact hfront mv hmem m' hm'

#print axioms refinement_four
#print axioms refinement_literal_four
end BB6.Agent32Raw30ZeroLB
