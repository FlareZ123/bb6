import Raw55SiblingProgressAccepted
import Raw55LBData
import Raw55RFData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55SiblingProgressAcceptedPlusLBRF

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent50TNFPilot

abbrev lbParent : PartialMachine := BB6.Agent9Raw55LBAudit.lbParent
abbrev rfParent : PartialMachine := BB6.Agent9Raw55RFAudit.rfParent

def siblingMatch (p : PartialMachine) : Bool :=
  decide (
    BB6.Agent9Raw55SiblingProgressAccepted.extendsTable lbParent p = true ∨
    BB6.Agent9Raw55SiblingProgressAccepted.extendsTable rfParent p = true)

theorem lbBound (m : Machine) (hm : compatible lbParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55LBAudit.all_branch m hm k d hk hd)
    (by decide)

theorem rfBound (m : Machine) (hm : compatible rfParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RFAudit.all_branch m hm k d hk hd)
    (by decide)

def remaining :=
  BB6.Agent9Raw55SiblingProgressAccepted.remaining.filter
    (fun e => !siblingMatch e.2)

theorem remaining_count : remaining.length = 219 := by decide

def branchMatches (p : PartialMachine) :=
  BB6.Agent9Raw55SiblingProgressAccepted.remaining.filter
    (fun e => BB6.Agent9Raw55SiblingProgressAccepted.extendsTable p e.2)

theorem lb_branch_match_count : (branchMatches lbParent).length = 8 := by decide
theorem rf_branch_match_count : (branchMatches rfParent).length = 14 := by decide

theorem sibling_removed_count :
    (BB6.Agent9Raw55SiblingProgressAccepted.remaining.filter
      (fun e => siblingMatch e.2)).length = 22 := by decide

theorem all_residuals_five_hole :
    remaining.all (fun e =>
      decide (BB6.Agent9Raw55SiblingProgressAccepted.holeCount e.2 = 5)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he0 : e ∈ BB6.Agent9Raw55SiblingProgressAccepted.remaining :=
    (List.mem_filter.mp he).1
  exact List.all_eq_true.mp
    BB6.Agent9Raw55SiblingProgressAccepted.all_residuals_five_hole e he0

theorem residual_holes (e : List Move × PartialMachine) (he : e ∈ remaining) :
    BB6.Agent9Raw55SiblingProgressAccepted.holeCount e.2 = 5 := by
  have h := List.all_eq_true.mp all_residuals_five_hole e he
  exact of_decide_eq_true h

theorem residual_completion_mass (e : List Move × PartialMachine)
    (he : e ∈ remaining) :
    25 ^ BB6.Agent9Raw55SiblingProgressAccepted.holeCount e.2 = 25^5 := by
  rw [residual_holes e he]

theorem siblingMatch_sound (p : PartialMachine)
    (h : siblingMatch p = true) (m : Machine)
    (hm : TNFQuotientCompatible p m) :
    WeightedBound 6766859 m := by
  simp only [siblingMatch, decide_eq_true_eq] at h
  rcases h with hLB | hRF
  · exact BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_quotientSafe
      hLB BB6.Agent9Raw55LBAudit.lbParent_root lbBound m hm
  · exact BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_quotientSafe
      hRF BB6.Agent9Raw55RFAudit.rfParent_root rfBound m hm

/-- The four already accepted branches RA/RE/LC/RD1 are extended by the
    independently source-gated LB and RF sibling Covers. -/
theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 6766859 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55SiblingProgressAccepted.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · by_cases hmatch : siblingMatch e.2 = true
    · exact Or.inl (siblingMatch_sound e.2 hmatch m hq)
    · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he, by simp [hmatch]⟩, hq⟩

theorem residual_mass_identity :
    219 * 25^5 + 406 * 25^5 = 25^7 := by decide

#print axioms lbBound
#print axioms rfBound
#print axioms lb_branch_match_count
#print axioms rf_branch_match_count
#print axioms sibling_removed_count
#print axioms remaining_count
#print axioms all_residuals_five_hole
#print axioms residual_holes
#print axioms residual_completion_mass
#print axioms siblingMatch_sound
#print axioms refined
#print axioms residual_mass_identity

end BB6.Agent9Raw55SiblingProgressAcceptedPlusLBRF
