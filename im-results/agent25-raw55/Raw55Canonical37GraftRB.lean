import Raw55Canonical37GraftAccepted
import Raw55RBData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Add the independently audited E1=0RB branch to the source-accepted
RA/RE/LC/1RD Raw55 refinement.  If the RB source gate succeeds, the
Raw55 conditional frontier falls from 241 to 229 five-hole Covers,
and the corresponding Canonical37 roster from 277 to 265.  This remains
a conditional frontier, not a complete Raw55 Cover or a BB(6) solution.
-/

namespace BB6.Agent25Raw55Canonical37GraftRB

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent47CanonicalRefinement
open BB6.Agent50TNFPilot
open BB6.Agent31FourHoleRoster

abbrev raw55Parent : PartialMachine := BB6.Agent25Raw55Cut.parent
abbrev rbParent : PartialMachine := BB6.Agent9Raw55RBAudit.rbParent
abbrev baseRemaining := BB6.Agent9Raw55SiblingProgressAccepted.remaining

def rbMatches := baseRemaining.filter
  (fun e => BB6.Agent9Raw55SiblingProgressAccepted.extendsTable rbParent e.2)

def remaining := baseRemaining.filter
  (fun e => !BB6.Agent9Raw55SiblingProgressAccepted.extendsTable rbParent e.2)

theorem rbBound (m : Machine) (hm : compatible rbParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RBAudit.all_branch m hm k d hk hd)
    (by decide)

theorem rbMatch_sound (p : PartialMachine)
    (h : BB6.Agent9Raw55SiblingProgressAccepted.extendsTable rbParent p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 6766859 m :=
  BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_quotientSafe
    h BB6.Agent9Raw55RBAudit.rbParent_root rbBound m hm

theorem rb_branch_match_count : rbMatches.length = 12 := by decide

theorem remaining_count : remaining.length = 229 := by decide

theorem all_residuals_five_hole :
    remaining.all (fun e =>
      decide (BB6.Agent9Raw55SiblingProgressAccepted.holeCount e.2 = 5)) = true := by
  decide

theorem residual_mass_identity :
    229 * 25^5 + 396 * 25^5 = 25^7 := by norm_num

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible raw55Parent m) :
    WeightedBound 6766859 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55SiblingProgressAccepted.refined m hm with h | ⟨e, he, hq⟩
  · exact Or.inl h
  · by_cases hmatch :
      BB6.Agent9Raw55SiblingProgressAccepted.extendsTable rbParent e.2 = true
    · exact Or.inl (rbMatch_sound e.2 hmatch m hq)
    · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he, by simp [hmatch]⟩, hq⟩

noncomputable abbrev baseRoster := BB6.Agent29Raw47AfterRaw112.roster37

theorem raw55_parent_count37 :
    (baseRoster.filter (fun e => sameTable e.2 raw55Parent)).length = 1 := by
  decide

noncomputable def canonical37RefinedRoster :=
  graftRoster raw55Parent remaining baseRoster

theorem canonical37Refined_count : canonical37RefinedRoster.length = 265 := by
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

#print axioms rb_branch_match_count
#print axioms remaining_count
#print axioms all_residuals_five_hole
#print axioms residual_mass_identity
#print axioms rbBound
#print axioms rbMatch_sound
#print axioms refined
#print axioms raw55_parent_count37
#print axioms canonical37Refined_count
#print axioms raw55_removed_absent
#print axioms canonical37Refined_sound

end BB6.Agent25Raw55Canonical37GraftRB
