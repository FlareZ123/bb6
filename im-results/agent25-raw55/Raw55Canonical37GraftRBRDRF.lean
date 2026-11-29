import Raw55Canonical37GraftAccepted
import Raw55RBData
import Raw55RDData
import Raw55RFData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Extend the source-accepted RA/RE/LC/1RD Raw55 refinement by the independent
E1=0RB, E1=0RD and E1=0RF sibling Covers.  The resulting conditional Raw55
frontier has 209 five-hole residuals; its Canonical37 graft has 245 obligations.
This is not a complete Raw55 Cover or a BB(6) solution.
-/

namespace BB6.Agent25Raw55Canonical37GraftRBRDRF

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent47CanonicalRefinement
open BB6.Agent50TNFPilot
open BB6.Agent31FourHoleRoster

abbrev raw55Parent : PartialMachine := BB6.Agent25Raw55Cut.parent
abbrev rbParent : PartialMachine := BB6.Agent9Raw55RBAudit.rbParent
abbrev rdParent : PartialMachine := BB6.Agent25Raw55RD.rdParent
abbrev rfParent : PartialMachine := BB6.Agent9Raw55RFAudit.rfParent
abbrev baseRemaining := BB6.Agent9Raw55SiblingProgressAccepted.remaining

def extendsTable := BB6.Agent9Raw55SiblingProgressAccepted.extendsTable

def rbMatches := baseRemaining.filter (fun e => extendsTable rbParent e.2)
def rdMatches := baseRemaining.filter (fun e => extendsTable rdParent e.2)
def rfMatches := baseRemaining.filter (fun e => extendsTable rfParent e.2)

def siblingMatch (p : PartialMachine) : Bool :=
  decide (extendsTable rbParent p = true ∨ extendsTable rdParent p = true ∨
    extendsTable rfParent p = true)

def remaining := baseRemaining.filter (fun e => !siblingMatch e.2)

theorem rbBound (m : Machine) (hm : compatible rbParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RBAudit.all_branch m hm k d hk hd)
    (by decide)

theorem rdBound (m : Machine) (hm : compatible rdParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent25Raw55RD.all_rd m hm k d hk hd)
    (by decide)

theorem rfBound (m : Machine) (hm : compatible rfParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RFAudit.all_branch m hm k d hk hd)
    (by decide)

theorem siblingMatch_sound (p : PartialMachine)
    (h : siblingMatch p = true) (m : Machine)
    (hm : TNFQuotientCompatible p m) :
    WeightedBound 6766859 m := by
  rcases of_decide_eq_true h with hRB | h
  · exact BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_quotientSafe
      hRB BB6.Agent9Raw55RBAudit.rbParent_root rbBound m hm
  · rcases h with hRD | hRF
    · exact BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_quotientSafe
        hRD BB6.Agent25Raw55RD.rdParent_root rdBound m hm
    · exact BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_quotientSafe
        hRF BB6.Agent9Raw55RFAudit.rfParent_root rfBound m hm

theorem rb_branch_match_count : rbMatches.length = 12 := by decide
theorem rd_branch_match_count : rdMatches.length = 6 := by decide
theorem rf_branch_match_count : rfMatches.length = 14 := by decide
theorem sibling_removed_count :
    (baseRemaining.filter (fun e => siblingMatch e.2)).length = 32 := by decide

theorem remaining_count : remaining.length = 209 := by decide

theorem all_residuals_five_hole :
    remaining.all (fun e =>
      decide (BB6.Agent9Raw55SiblingProgressAccepted.holeCount e.2 = 5)) = true := by
  decide

theorem residual_mass_identity :
    209 * 25^5 + 416 * 25^5 = 25^7 := by norm_num

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible raw55Parent m) :
    WeightedBound 6766859 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55SiblingProgressAccepted.refined m hm with h | ⟨e, he, hq⟩
  · exact Or.inl h
  · by_cases hmatch : siblingMatch e.2 = true
    · exact Or.inl (siblingMatch_sound e.2 hmatch m hq)
    · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he, by simp [hmatch]⟩, hq⟩

noncomputable abbrev baseRoster := BB6.Agent29Raw47AfterRaw112.roster37

theorem raw55_parent_count37 :
    (baseRoster.filter (fun e => sameTable e.2 raw55Parent)).length = 1 := by
  decide

noncomputable def canonical37RefinedRoster :=
  graftRoster raw55Parent remaining baseRoster

theorem canonical37Refined_count : canonical37RefinedRoster.length = 245 := by
  decide

theorem raw55_removed_absent :
    (canonical37RefinedRoster.filter
      (fun e => sameTable e.2 raw55Parent)).length = 0 := by
  decide

theorem canonical37Refined_sound :
    ∀ m, compatible BB6.Agent50TNFPilot.root m →
      WeightedBound 6766859 m ∨
        ∃ e ∈ canonical37RefinedRoster, TNFQuotientCompatible e.2 m :=
  BB6.Agent9Raw55Canonical37GraftAccepted.quotient_graft_sound
    BB6.Agent29Raw47AfterRaw112.sound_integrated refined

theorem raw55_completion_mass_delta :
    25^7 - 209 * 25^5 = 416 * 25^5 := by norm_num

#print axioms rb_branch_match_count
#print axioms rd_branch_match_count
#print axioms rf_branch_match_count
#print axioms sibling_removed_count
#print axioms remaining_count
#print axioms all_residuals_five_hole
#print axioms residual_mass_identity
#print axioms rbBound
#print axioms rdBound
#print axioms rfBound
#print axioms siblingMatch_sound
#print axioms refined
#print axioms raw55_parent_count37
#print axioms canonical37Refined_count
#print axioms raw55_removed_absent
#print axioms canonical37Refined_sound
#print axioms raw55_completion_mass_delta

end BB6.Agent25Raw55Canonical37GraftRBRDRF
