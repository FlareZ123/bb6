import Raw55ParentRefinementRBRDRF
import Raw55ZeroRCSubparents
import Raw55ZeroRCStage2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Extend the source-checked local Raw55 refinement by the ten disjoint E1=0RC
C1 subparent Covers. Stage 1 discharges four exact five-hole residuals and
Stage 2 discharges six more, using the nineteen nested-return nonhalting
families in Raw55ZeroRCRecursion. This remains a conditional local Cover.
-/

namespace BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent50TNFPilot
open BB6.Agent31FourHoleRoster

abbrev raw55Parent : PartialMachine :=
  BB6.Agent25Raw55ParentRefinementRBRDRF.raw55Parent
abbrev baseRemaining :=
  BB6.Agent25Raw55ParentRefinementRBRDRF.remaining

def zeroRCMatch (p : PartialMachine) : Bool :=
  decide (BB6.Agent9Raw55ZeroRC.selected p = true ∨
    BB6.Agent9Raw55ZeroRCStage2.selected p = true)

def remaining := baseRemaining.filter (fun e => !zeroRCMatch e.2)

theorem zeroRCMatch_sound (p : PartialMachine)
    (h : zeroRCMatch p = true) (m : Machine)
    (hm : TNFQuotientCompatible p m) :
    WeightedBound 6766859 m := by
  rcases of_decide_eq_true h with h1 | h2
  · exact Nat.le_trans
      (BB6.Agent9Raw55ZeroRC.selected_sound p h1 m hm)
      (by decide)
  · exact Nat.le_trans
      (BB6.Agent9Raw55ZeroRCStage2.selected_sound p h2 m hm)
      (by decide)

theorem stage1_match_count :
    (baseRemaining.filter (fun e =>
      BB6.Agent9Raw55ZeroRC.selected e.2)).length = 4 := by decide

theorem stage2_match_count :
    (baseRemaining.filter (fun e =>
      BB6.Agent9Raw55ZeroRCStage2.selected e.2)).length = 6 := by decide

theorem zeroRC_removed_count :
    (baseRemaining.filter (fun e => zeroRCMatch e.2)).length = 10 := by decide

theorem remaining_count : remaining.length = 199 := by decide

theorem all_residuals_five_hole :
    remaining.all (fun e =>
      decide (BB6.Agent9Raw55SiblingProgressAccepted.holeCount e.2 = 5)) = true := by
  decide

theorem residual_mass_identity :
    199 * 25^5 + 426 * 25^5 = 25^7 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible raw55Parent m) :
    WeightedBound 6766859 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55ParentRefinementRBRDRF.refined m hm with h | ⟨e, he, hq⟩
  · exact Or.inl h
  · by_cases hmatch : zeroRCMatch e.2 = true
    · exact Or.inl (zeroRCMatch_sound e.2 hmatch m hq)
    · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he, by simp [hmatch]⟩, hq⟩

theorem raw55_completion_mass_delta :
    25^7 - 199 * 25^5 = 426 * 25^5 := by decide

#print axioms stage1_match_count
#print axioms stage2_match_count
#print axioms zeroRC_removed_count
#print axioms remaining_count
#print axioms all_residuals_five_hole
#print axioms residual_mass_identity
#print axioms zeroRCMatch_sound
#print axioms refined
#print axioms raw55_completion_mass_delta

end BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC
