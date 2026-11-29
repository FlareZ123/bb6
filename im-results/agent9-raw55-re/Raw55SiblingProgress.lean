import Raw55Progress
import Raw55RDData
import Raw55REData
import Raw55LCData
import Raw55LBData
import Raw55RFData
import Raw55RD1Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55SiblingProgress

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent50TNFPilot

abbrev rdParent : PartialMachine := BB6.Agent25Raw55RD.rdParent
abbrev reParent : PartialMachine := BB6.Agent9Raw55REAudit.reParent
abbrev lcParent : PartialMachine := BB6.Agent9Raw55LCAudit.lcParent
abbrev lbParent : PartialMachine := BB6.Agent9Raw55LBAudit.lbParent
abbrev rfParent : PartialMachine := BB6.Agent9Raw55RFAudit.rfParent
abbrev rd1Parent : PartialMachine := BB6.Agent9Raw55RD1Audit.rd1Parent

/-- Every defined transition of p is retained, unchanged, by q. -/
def extendsTable (p q : PartialMachine) : Bool :=
  (List.finRange 6).all fun i =>
    [false,true].all fun b =>
      decide (p (i,b) = none ∨ q (i,b) = p (i,b))

theorem extendsTable_at {p q : PartialMachine}
    (h : extendsTable p q = true) (s : Slot) :
    p s = none ∨ q s = p s := by
  unfold extendsTable at h
  have hi := List.all_eq_true.mp h s.1 (List.mem_finRange s.1)
  have hb : s.2 ∈ [false,true] := by cases s.2 <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp hi s.2 hb)

theorem extendsTable_sound {p q : PartialMachine}
    (h : extendsTable p q = true) (m : Machine) :
    compatible q m → compatible p m := by
  intro hm s t hp
  rcases extendsTable_at h s with hnone | heq
  · rw [hp] at hnone
    contradiction
  · apply hm s t
    rw [heq]
    exact hp

theorem extendsTable_root {p q : PartialMachine}
    (h : extendsTable p q = true)
    (hp : p initialSlot = some (some ⟨true,true,1⟩)) :
    q initialSlot = some (some ⟨true,true,1⟩) := by
  rcases extendsTable_at h initialSlot with hnone | heq
  · rw [hp] at hnone
    contradiction
  · rw [heq, hp]

theorem rdBound (m : Machine) (hm : compatible rdParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent25Raw55RD.all_rd m hm k d hk hd)
    (by decide)

theorem reBound (m : Machine) (hm : compatible reParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55REAudit.all_re m hm k d hk hd)
    (by decide)

theorem lcBound (m : Machine) (hm : compatible lcParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55LCAudit.all_branch m hm k d hk hd)
    (by decide)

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

theorem rd1Bound (m : Machine) (hm : compatible rd1Parent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RD1Audit.all_branch m hm k d hk hd)
    (by decide)

/-- Lift a branch Cover through any more-defined residual table, then through
    the existing TNF quotient compatibility relation. -/
theorem extendsTable_quotientSafe {p q : PartialMachine}
    (h : extendsTable p q = true)
    (hp : p initialSlot = some (some ⟨true,true,1⟩))
    (hbound : ∀ m, compatible p m → WeightedBound 6766859 m)
    (m : Machine) (hm : TNFQuotientCompatible q m) :
    WeightedBound 6766859 m := by
  have hroot : q initialSlot = some (some ⟨true,true,1⟩) :=
    extendsTable_root h hp
  have hq : ∀ m, compatible q m → WeightedBound 6766859 m := by
    intro m hm
    exact hbound m (extendsTable_sound h m hm)
  exact quotientSafe hroot hq m hm

/-- Six source-checkable E1 branches: 0RD, 0RE, 1LC, 1RD, 0LB and 0RF. -/
def siblingMatch (p : PartialMachine) : Bool :=
  decide (
    extendsTable rdParent p = true ∨
    extendsTable reParent p = true ∨
    extendsTable lcParent p = true ∨
    extendsTable rd1Parent p = true ∨
    extendsTable lbParent p = true ∨
    extendsTable rfParent p = true)

theorem siblingMatch_sound (p : PartialMachine)
    (h : siblingMatch p = true) (m : Machine)
    (hm : TNFQuotientCompatible p m) :
    WeightedBound 6766859 m := by
  rcases of_decide_eq_true h with hRD | h
  · exact extendsTable_quotientSafe h BB6.Agent25Raw55RD.rdParent_root rdBound m hm
  · rcases h with hRE | h
    · exact extendsTable_quotientSafe h BB6.Agent9Raw55REAudit.reParent_root reBound m hm
    · rcases h with hLC | h
      · exact extendsTable_quotientSafe h BB6.Agent9Raw55LCAudit.lcParent_root lcBound m hm
      · rcases h with hRD1 | h
        · exact extendsTable_quotientSafe h BB6.Agent9Raw55RD1Audit.rd1Parent_root rd1Bound m hm
        · rcases h with hLB | hRF
          · exact extendsTable_quotientSafe h BB6.Agent9Raw55LBAudit.lbParent_root lbBound m hm
          · exact extendsTable_quotientSafe h BB6.Agent9Raw55RFAudit.rfParent_root rfBound m hm

/-- The three previously proved sweep cylinders are already removed by
    Raw55Progress. The six E1 branches remove another 46 disjoint open leaves. -/
def remaining :=
  BB6.Agent25Raw55Progress.remaining.filter (fun e => !siblingMatch e.2)

theorem remaining_count : remaining.length = 225 := by decide

/-- Exact residual leaves covered by each complete E1 branch parent. -/
def branchMatches (p : PartialMachine) :=
  BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p e.2)

theorem rd_branch_match_count : (branchMatches rdParent).length = 6 := by decide
theorem re_branch_match_count : (branchMatches reParent).length = 6 := by decide
theorem lc_branch_match_count : (branchMatches lcParent).length = 6 := by decide
theorem rd1_branch_match_count : (branchMatches rd1Parent).length = 6 := by decide
theorem lb_branch_match_count : (branchMatches lbParent).length = 8 := by decide
theorem rf_branch_match_count : (branchMatches rfParent).length = 14 := by decide

theorem sibling_removed_count :
    (BB6.Agent25Raw55Progress.remaining.filter (fun e => siblingMatch e.2)).length = 46 := by
  decide

/-- Number of undefined transition slots in a six-state partial machine. -/
def holeCount (p : PartialMachine) : Nat :=
  (List.finRange 6).foldl (fun n i =>
    n + (if p (i,false) = none then 1 else 0) +
      (if p (i,true) = none then 1 else 0)) 0

theorem raw55_parent_hole_count :
    holeCount BB6.Agent25Raw55Cut.parent = 7 := by decide

theorem all_residuals_five_hole :
    remaining.all (fun e => decide (holeCount e.2 = 5)) = true := by decide

theorem residual_holes (e : List Move × PartialMachine) (he : e ∈ remaining) :
    holeCount e.2 = 5 := by
  have h := List.all_eq_true.mp all_residuals_five_hole e he
  exact of_decide_eq_true h

theorem raw55_parent_completion_mass :
    25 ^ holeCount BB6.Agent25Raw55Cut.parent = 25^7 := by
  rw [raw55_parent_hole_count]

theorem residual_completion_mass (e : List Move × PartialMachine)
    (he : e ∈ remaining) :
    25 ^ holeCount e.2 = 25^5 := by
  rw [residual_holes e he]

/-- Source-conditional Raw55 refinement: the 274-leaf cut is reduced to 225
    residual Cover obligations, at the common global weighted floor. -/
theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 6766859 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl (by
      intro k d hk hd
      exact Nat.le_trans (h k d hk hd) (by decide))
  · by_cases hmatch : siblingMatch e.2 = true
    · exact Or.inl (siblingMatch_sound e.2 hmatch m hq)
    · exact Or.inr ⟨e, List.mem_filter.mpr ⟨he, by simp [hmatch]⟩, hq⟩

theorem residual_mass_identity :
    225 * 25^5 + 400 * 25^5 = 25^7 := by norm_num

#print axioms remaining_count
#print axioms rd_branch_match_count
#print axioms re_branch_match_count
#print axioms lc_branch_match_count
#print axioms rd1_branch_match_count
#print axioms lb_branch_match_count
#print axioms rf_branch_match_count
#print axioms sibling_removed_count
#print axioms raw55_parent_hole_count
#print axioms all_residuals_five_hole
#print axioms residual_holes
#print axioms raw55_parent_completion_mass
#print axioms residual_completion_mass
#print axioms rdBound
#print axioms reBound
#print axioms lcBound
#print axioms lbBound
#print axioms rfBound
#print axioms rd1Bound
#print axioms refined
#print axioms residual_mass_identity

end BB6.Agent9Raw55SiblingProgress
