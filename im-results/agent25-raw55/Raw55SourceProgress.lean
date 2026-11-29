import Raw55Progress
import Raw55RAData
import Raw55RBData
import Raw55REData
import Raw55LCData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent25Raw55SourceProgress

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent50TNFPilot

abbrev raParent : PartialMachine := BB6.Agent9Raw55RAAudit.raParent
abbrev rbParent : PartialMachine := BB6.Agent9Raw55RBAudit.rbParent
abbrev reParent : PartialMachine := BB6.Agent9Raw55REAudit.reParent
abbrev lcParent : PartialMachine := BB6.Agent9Raw55LCAudit.lcParent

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

theorem raBound (m : Machine) (hm : compatible raParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RAAudit.all_branch m hm k d hk hd)
    (by decide)

theorem rbBound (m : Machine) (hm : compatible rbParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RBAudit.all_branch m hm k d hk hd)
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

/-- Lift a branch Cover through a more-defined residual table, then through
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

/-- Four E1 sibling branches: 0RA, 0RB, 0RE and 1LC; their original-source closures are jointly audited by the Canonical37 workflow. -/
def siblingMatch (p : PartialMachine) : Bool :=
  decide (
    extendsTable raParent p = true ∨
    extendsTable rbParent p = true ∨
    extendsTable reParent p = true ∨
    extendsTable lcParent p = true)

theorem siblingMatch_sound (p : PartialMachine)
    (h : siblingMatch p = true) (m : Machine)
    (hm : TNFQuotientCompatible p m) :
    WeightedBound 6766859 m := by
  rcases of_decide_eq_true h with hRA | h
  · exact extendsTable_quotientSafe h BB6.Agent9Raw55RAAudit.raParent_root raBound m hm
  · rcases h with hRB | h
    · exact extendsTable_quotientSafe h BB6.Agent9Raw55RBAudit.rbParent_root rbBound m hm
    · rcases h with hRE | hLC
      · exact extendsTable_quotientSafe h BB6.Agent9Raw55REAudit.reParent_root reBound m hm
      · exact extendsTable_quotientSafe h BB6.Agent9Raw55LCAudit.lcParent_root lcBound m hm

/-- The three sweep cylinders are removed by Raw55Progress; the four E1
    branch Covers remove another 36 residuals when their source gate passes. -/
def remaining :=
  BB6.Agent25Raw55Progress.remaining.filter (fun e => !siblingMatch e.2)

theorem remaining_count : remaining.length = 235 := by decide

/-- Exact residual leaves covered by each complete E1 branch parent. -/
def branchMatches (p : PartialMachine) :=
  BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p e.2)

theorem ra_branch_match_count : (branchMatches raParent).length = 12 := by decide
theorem rb_branch_match_count : (branchMatches rbParent).length = 12 := by decide
theorem re_branch_match_count : (branchMatches reParent).length = 6 := by decide
theorem lc_branch_match_count : (branchMatches lcParent).length = 6 := by decide

theorem sibling_removed_count :
    (BB6.Agent25Raw55Progress.remaining.filter (fun e => siblingMatch e.2)).length = 36 := by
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

/-- Source-conditional Raw55 refinement: the 274-leaf cut is reduced to 235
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
    235 * 25^5 + 390 * 25^5 = 25^7 := by norm_num

#print axioms remaining_count
#print axioms ra_branch_match_count
#print axioms rb_branch_match_count
#print axioms re_branch_match_count
#print axioms lc_branch_match_count
#print axioms sibling_removed_count
#print axioms raw55_parent_hole_count
#print axioms all_residuals_five_hole
#print axioms residual_holes
#print axioms raw55_parent_completion_mass
#print axioms residual_completion_mass
#print axioms raBound
#print axioms rbBound
#print axioms reBound
#print axioms lcBound
#print axioms refined
#print axioms residual_mass_identity

end BB6.Agent25Raw55SourceProgress
