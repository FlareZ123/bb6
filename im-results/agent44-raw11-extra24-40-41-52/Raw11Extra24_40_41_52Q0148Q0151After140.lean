import Raw11Extra24_40_41_52After140
import Raw11Q0148Q0151ConditionalAfterSix
import Agent5Raw11Extra126
import Agent5Raw11Extra127
import Agent5Raw11Extra128
import Agent5Raw11Extra129
import Agent5Raw11Extra130
import Agent5Raw11Extra137

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Joint Raw11 residual consumer on the exact 138-entry remainder after the
q0-148/q0-151 conditional seam.

It consumes the four selected-root-accepted Extra24/40/41/52 Covers and
imports six separately source-accepted Raw11-extra parent Covers (126,127,
128,129,130,137). The q0-148 and coarse q0-151 Covers remain explicit
hypotheses. The remaining list is computed by exact sameTable removal; the
kernel prints its length and the six membership bits below. Do not claim a
numerical reduction until those computations are recorded in a proved census
theorem.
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

abbrev parent126 : PartialMachine := BB6.Agent5Raw11Extra126.parent
abbrev parent127 : PartialMachine := BB6.Agent5Raw11Extra127.parent
abbrev parent128 : PartialMachine := BB6.Agent5Raw11Extra128.parent
abbrev parent129 : PartialMachine := BB6.Agent5Raw11Extra129.parent
abbrev parent130 : PartialMachine := BB6.Agent5Raw11Extra130.parent
abbrev parent137 : PartialMachine := BB6.Agent5Raw11Extra137.parent

abbrev q0148 : PartialMachine :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.q0148
abbrev q0151 : PartialMachine :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.q0151

def prior : List PartialMachine :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.remBoth

def cappedParents : List PartialMachine :=
  [parent126, parent127, parent128, parent129, parent130, parent137]

def closed : List PartialMachine :=
  [parent24, parent40, parent41, parent52] ++ cappedParents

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

theorem closed_codes_nodup : (closed.map tableCode).Nodup := by
  decide +kernel

/-- Exact kernel-computed census diagnostics, promoted to theorems after the
    membership vector is read from this source-closure run. -/
#eval remaining.length
#eval cappedParents.map tableCode
#eval cappedParents.map (fun p => prior.any (fun q => Q0ExhaustiveTree.sameTable q p))

theorem raw11_cover_from_remaining (B : Nat) (hB : 59642 ≤ B)
    (h148 : Cover (WeightedBound 6164) q0148)
    (h151 : Cover (WeightedBound 59642) q0151)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.cover_from_138 B hB h148 h151
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp [closed, cappedParents] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent24_cover B (by omega)
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent40_cover B (by omega)
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent41_cover B (by omega)
        · exact BB6.Agent44Raw11Extra24_40_41_52After140.parent52_cover B (by omega)
        · exact Q0RosterConsume.liftCover (A := 167) (B := B) (by omega) BB6.Agent5Raw11Extra126.cover
        · exact Q0RosterConsume.liftCover (A := 168) (B := B) (by omega) BB6.Agent5Raw11Extra127.cover
        · exact Q0RosterConsume.liftCover (A := 125) (B := B) (by omega) BB6.Agent5Raw11Extra128.cover
        · exact Q0RosterConsume.liftCover (A := 214) (B := B) (by omega) BB6.Agent5Raw11Extra129.cover
        · exact Q0RosterConsume.liftCover (A := 131) (B := B) (by omega) BB6.Agent5Raw11Extra130.cover
        · exact Q0RosterConsume.liftCover (A := 180) (B := B) (by omega) BB6.Agent5Raw11Extra137.cover
      ) hRemaining)

#check member24_in_138
#check member40_in_138
#check member41_in_138
#check member52_in_138
#check closed_codes_nodup
#check raw11_cover_from_remaining
#print axioms member24_in_138
#print axioms member40_in_138
#print axioms member41_in_138
#print axioms member52_in_138
#print axioms closed_codes_nodup
#print axioms raw11_cover_from_remaining

end BB6.Agent44Raw11Extra24_40_41_52Q0148Q0151After140
