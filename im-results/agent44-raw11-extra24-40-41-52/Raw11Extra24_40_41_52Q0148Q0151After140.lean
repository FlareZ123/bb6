import Raw11Extra24_40_41_52After140
import Raw11Q0148Q0151ConditionalAfterSix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Joint 138-to-134 successor on the exact Raw11 residual roster.

The q0-148/q0-151 conditional consumer first removes those two exact parents
from the 140-entry predecessor. This module then removes the four additional
source-accepted Extra24/40/41/52 parents from that exact 138-entry remainder.
The only unresolved parent-level assumptions are the q0-148 and q0-151 Covers;
the final residual interface has 134 Cover hypotheses.
-/
namespace BB6.Agent44Raw11Extra24_40_41_52Q0148Q0151After140

open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

abbrev parent24 : PartialMachine :=
  BB6.Agent44Raw11Extra24_40_41_52After140.parent24
abbrev parent40 : PartialMachine :=
  BB6.Agent44Raw11Extra24_40_41_52After140.parent40
abbrev parent41 : PartialMachine :=
  BB6.Agent44Raw11Extra24_40_41_52After140.parent41
abbrev parent52 : PartialMachine :=
  BB6.Agent44Raw11Extra24_40_41_52After140.parent52

abbrev q0148 : PartialMachine :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.q0148
abbrev q0151 : PartialMachine :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.q0151

def prior : List PartialMachine :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.remBoth

def closed : List PartialMachine := [parent24, parent40, parent41, parent52]

def remaining : List PartialMachine :=
  Q0RosterConsume.removeCovered prior closed

theorem member24_in_138 : parent24 ∈ prior := by
  have h : prior.any (fun p => Q0ExhaustiveTree.sameTable p parent24) = true := by
    decide +kernel
  obtain ⟨p, hp, hsame⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound hsame) ▸ hp

theorem member40_in_138 : parent40 ∈ prior := by
  have h : prior.any (fun p => Q0ExhaustiveTree.sameTable p parent40) = true := by
    decide +kernel
  obtain ⟨p, hp, hsame⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound hsame) ▸ hp

theorem member41_in_138 : parent41 ∈ prior := by
  have h : prior.any (fun p => Q0ExhaustiveTree.sameTable p parent41) = true := by
    decide +kernel
  obtain ⟨p, hp, hsame⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound hsame) ▸ hp

theorem member52_in_138 : parent52 ∈ prior := by
  have h : prior.any (fun p => Q0ExhaustiveTree.sameTable p parent52) = true := by
    decide +kernel
  obtain ⟨p, hp, hsame⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound hsame) ▸ hp

theorem remaining_census : (prior.length, remaining.length) = (138, 134) := by
  decide +kernel

theorem closed_codes_nodup : (closed.map tableCode).Nodup := by
  decide +kernel

/-- The 134 residual Covers plus the two separately named q-parent Covers
    account for 136 open parent obligations in total. -/
theorem total_open_parent_obligations : remaining.length + 2 = 136 := by
  have h := remaining_census
  omega

theorem raw11_cover_from_134 (B : Nat) (hB : 59642 ≤ B)
    (h148 : Cover (WeightedBound 6164) q0148)
    (h151 : Cover (WeightedBound 59642) q0151)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.cover_from_138 B hB h148 h151
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp [closed] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent24_cover B (by omega)
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent40_cover B (by omega)
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent41_cover B (by omega)
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent52_cover B (by omega)
      ) hRemaining)

#check member24_in_138
#check member40_in_138
#check member41_in_138
#check member52_in_138
#check remaining_census
#check closed_codes_nodup
#check total_open_parent_obligations
#check raw11_cover_from_134
#print axioms member24_in_138
#print axioms member40_in_138
#print axioms member41_in_138
#print axioms member52_in_138
#print axioms remaining_census
#print axioms closed_codes_nodup
#print axioms total_open_parent_obligations
#print axioms raw11_cover_from_134

end BB6.Agent44Raw11Extra24_40_41_52Q0148Q0151After140
