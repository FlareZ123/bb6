import Raw55Progress
import Raw55RAData
import Raw55REData
import Raw55LCData
import Raw55RD1Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55SiblingProgressAccepted

open BB6Coverage
open BB6.Agent13BlankDelay
open BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
open BB6.Agent50TNFPilot

abbrev raParent : PartialMachine := BB6.Agent9Raw55RAAudit.raParent
abbrev reParent : PartialMachine := BB6.Agent9Raw55REAudit.reParent
abbrev lcParent : PartialMachine := BB6.Agent9Raw55LCAudit.lcParent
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

theorem raBound (m : Machine) (hm : compatible raParent m) :
    WeightedBound 6766859 m := by
  intro k d hk hd
  exact Nat.le_trans
    (BB6.Agent9Raw55RAAudit.all_branch m hm k d hk hd)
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

/-- Four source-accepted E1 branches: 0RA, 0RE, 1LC and 1RD. -/
def siblingMatch (p : PartialMachine) : Bool :=
  decide (
    extendsTable raParent p = true ∨
    extendsTable reParent p = true ∨
    extendsTable lcParent p = true ∨
    extendsTable rd1Parent p = true)

theorem siblingMatch_sound (p : PartialMachine)
    (h : siblingMatch p = true) (m : Machine)
    (hm : TNFQuotientCompatible p m) :
    WeightedBound 6766859 m := by
  change decide (
    extendsTable raParent p = true ∨
    extendsTable reParent p = true ∨
    extendsTable lcParent p = true ∨
    extendsTable rd1Parent p = true) = true at h
  have hbranches := of_decide_eq_true h
  rcases hbranches with hRA | hRE | hLC | hRD1
  · exact extendsTable_quotientSafe hRA BB6.Agent9Raw55RAAudit.raParent_root raBound m hm
  · exact extendsTable_quotientSafe hRE BB6.Agent9Raw55REAudit.reParent_root reBound m hm
  · exact extendsTable_quotientSafe hLC BB6.Agent9Raw55LCAudit.lcParent_root lcBound m hm
  · exact extendsTable_quotientSafe hRD1 BB6.Agent9Raw55RD1Audit.rd1Parent_root rd1Bound m hm

/-- The three previously proved sweep cylinders are already removed by
    Raw55Progress. The four accepted E1 branches remove 30 more open leaves. -/
def remaining :=
  BB6.Agent25Raw55Progress.remaining.filter (fun e => !siblingMatch e.2)

theorem remaining_count : remaining.length = 241 := by decide

/-- Exact residual leaves covered by each complete E1 branch parent. -/
def branchMatches (p : PartialMachine) :=
  BB6.Agent25Raw55Progress.remaining.filter (fun e => extendsTable p e.2)

theorem ra_branch_match_count : (branchMatches raParent).length = 12 := by decide
theorem re_branch_match_count : (branchMatches reParent).length = 6 := by decide
theorem lc_branch_match_count : (branchMatches lcParent).length = 6 := by decide
theorem rd1_branch_match_count : (branchMatches rd1Parent).length = 6 := by decide

theorem sibling_removed_count :
    (BB6.Agent25Raw55Progress.remaining.filter (fun e => siblingMatch e.2)).length = 30 := by
  decide

/-- Number of undefined transition slots in a six-state partial machine. -/
def holeCount (p : PartialMachine) : Nat :=
  (List.finRange 6).foldl (fun n i =>
    n + (if p (i,false) = none then 1 else 0) +
      (if p (i,true) = none then 1 else 0)) 0

theorem raw55_parent_hole_count :
    holeCount BB6.Agent25Raw55Cut.parent = 7 := by decide

theorem filter_partition_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases hp : p x <;> simp [hp, ih] <;> omega

/-- The three explicit Raw55 sweep cylinders each have five undefined slots. -/
theorem all_sweep_kinds_five_hole :
    BB6.Agent25Raw55Progress.kinds.all
      (fun k => decide (holeCount (BB6.Agent25Raw55Sweep.table k) = 5)) = true := by decide

/-- The 271-entry post-sweep frontier consists entirely of five-hole tables. -/
theorem all_progress_residuals_five_hole :
    BB6.Agent25Raw55Progress.remaining.all
      (fun e => decide (holeCount e.2 = 5)) = true := by decide

/-- Every one of the 274 cut leaves is either a five-hole sweep cylinder or
    a five-hole post-sweep residual. -/
theorem all_cut_residuals_five_hole :
    BB6.Agent25Raw55Cut.canonicalRemaining.all
      (fun e => decide (holeCount e.2 = 5)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  by_cases hs : BB6.Agent25Raw55Progress.sweepMatch e.2 = true
  · obtain ⟨k, hk, hmatch⟩ := List.any_eq_true.mp hs
    have heq := BB6.Agent25Raw55Progress.equalTable_sound hmatch
    rw [heq]
    exact List.all_eq_true.mp all_sweep_kinds_five_hole k hk
  · have heRemaining : e ∈ BB6.Agent25Raw55Progress.remaining :=
      List.mem_filter.mpr ⟨he, by simp [hs]⟩
    exact List.all_eq_true.mp all_progress_residuals_five_hole e heRemaining

/-- Exactly three of the 274 cut leaves are the established sweep cylinders. -/
theorem sweep_removed_count :
    (BB6.Agent25Raw55Cut.canonicalRemaining.filter
      (fun e => BB6.Agent25Raw55Progress.sweepMatch e.2)).length = 3 := by
  have hpart := filter_partition_length
    (fun e : List Move × PartialMachine => BB6.Agent25Raw55Progress.sweepMatch e.2)
    BB6.Agent25Raw55Cut.canonicalRemaining
  have hremaining :
      (BB6.Agent25Raw55Cut.canonicalRemaining.filter
        (fun e => !BB6.Agent25Raw55Progress.sweepMatch e.2)).length = 271 := by
    simpa [BB6.Agent25Raw55Progress.remaining] using
      BB6.Agent25Raw55Progress.remaining_count
  have hcut : BB6.Agent25Raw55Cut.canonicalRemaining.length = 274 :=
    BB6.Agent25Raw55Cut.canonical_count
  omega

theorem progress_residual_holes (e : List Move × PartialMachine)
    (he : e ∈ BB6.Agent25Raw55Progress.remaining) :
    holeCount e.2 = 5 := by
  have h := List.all_eq_true.mp all_progress_residuals_five_hole e he
  exact of_decide_eq_true h

theorem all_residuals_five_hole :
    remaining.all (fun e => decide (holeCount e.2 = 5)) = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he0 : e ∈ BB6.Agent25Raw55Progress.remaining :=
    (List.mem_filter.mp he).1
  exact List.all_eq_true.mp all_progress_residuals_five_hole e he0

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

/-- Source-conditional Raw55 refinement using only four source-accepted
    E1 branch Covers, leaving 241 five-hole residual Cover obligations. -/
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
    241 * 25^5 + 384 * 25^5 = 25^7 := by decide

#print axioms remaining_count
#print axioms ra_branch_match_count
#print axioms re_branch_match_count
#print axioms lc_branch_match_count
#print axioms rd1_branch_match_count
#print axioms sibling_removed_count
#print axioms raw55_parent_hole_count
#print axioms filter_partition_length
#print axioms all_sweep_kinds_five_hole
#print axioms all_cut_residuals_five_hole
#print axioms sweep_removed_count
#print axioms all_progress_residuals_five_hole
#print axioms progress_residual_holes
#print axioms all_residuals_five_hole
#print axioms residual_holes
#print axioms raw55_parent_completion_mass
#print axioms residual_completion_mass
#print axioms raBound
#print axioms reBound
#print axioms lcBound
#print axioms rd1Bound
#print axioms extendsTable_sound
#print axioms siblingMatch_sound
#print axioms refined
#print axioms residual_mass_identity

end BB6.Agent9Raw55SiblingProgressAccepted
