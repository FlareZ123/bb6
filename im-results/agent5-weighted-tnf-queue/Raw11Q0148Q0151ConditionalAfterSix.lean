import Raw11Extra61And69AfterExtra66
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Independent two-parent cut on the exact six-Extra-parent Raw11 frontier.

Unlike a chained consumer, this module does not import either multi-million-node
generated q0 parent. Its only new safety assumptions are the two explicitly
typed Covers for the literal seven-hole tables. Thus the roster calculations
can be kernel-checked independently of the parent recovery, and either parent
can be consumed first. The both-parent interface has 138 remaining obligations.
Until the two Covers and the exact six-parent predecessor are source-accepted,
this is a conditional source candidate, not an accepted roster decrement.
-/
namespace BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

def q0148 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def q0151 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def prior : List PartialMachine :=
  BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66.remaining
def rem148 : List PartialMachine := Q0RosterConsume.removeCovered prior [q0148]
def rem151 : List PartialMachine := Q0RosterConsume.removeCovered prior [q0151]
def remBoth : List PartialMachine := Q0RosterConsume.removeCovered prior [q0148,q0151]

theorem code148 : tableCode q0148 = 27168822759015208 := by decide +kernel
theorem code151 : tableCode q0151 = 27168823685762536 := by decide +kernel

theorem distinct_parents : q0148 ≠ q0151 := by
  intro h
  have hc := congrArg tableCode h
  rw [code148, code151] at hc
  omega

theorem member148 : q0148 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q q0148) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem member151 : q0151 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q q0151) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem census : (prior.length, rem148.length, rem151.length, remBoth.length) =
    (140,139,139,138) := by decide +kernel

/-- Removal of two sets of exact tables is independent of scheduling order.
    The statement is equality of lists, not just equality of their lengths. -/
theorem remove_append (frontier a b : List PartialMachine) :
    Q0RosterConsume.removeCovered (Q0RosterConsume.removeCovered frontier a) b =
      Q0RosterConsume.removeCovered frontier (a ++ b) := by
  induction frontier with
  | nil => rfl
  | cons p ps ih =>
    simp only [Q0RosterConsume.removeCovered, List.filter_cons, List.any_append] at *
    cases ha : a.any (Q0ExhaustiveTree.sameTable p) <;>
      cases hb : b.any (Q0ExhaustiveTree.sameTable p) <;>
      simp [ha,hb,ih]

theorem remove_comm (frontier a b : List PartialMachine) :
    Q0RosterConsume.removeCovered (Q0RosterConsume.removeCovered frontier a) b =
      Q0RosterConsume.removeCovered (Q0RosterConsume.removeCovered frontier b) a := by
  rw [remove_append, remove_append]
  induction frontier with
  | nil => rfl
  | cons p ps ih =>
    simp only [Q0RosterConsume.removeCovered, List.filter_cons, List.any_append] at *
    cases ha : a.any (Q0ExhaustiveTree.sameTable p) <;>
      cases hb : b.any (Q0ExhaustiveTree.sameTable p) <;>
      simp [ha,hb,ih, Bool.and_comm]

theorem after148_then151 :
    Q0RosterConsume.removeCovered rem148 [q0151] = remBoth := by
  exact remove_append prior [q0148] [q0151]

theorem after151_then148 :
    Q0RosterConsume.removeCovered rem151 [q0148] = remBoth := by
  unfold rem151 remBoth
  rw [remove_comm prior [q0151] [q0148]]
  exact remove_append prior [q0148] [q0151]

theorem cover_from_139_q0148 (B : Nat) (hB : 6164 ≤ B)
    (h148 : Cover (WeightedBound 6164) q0148)
    (hRem : ∀ p ∈ rem148, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66.raw11_cover_from_140 B (by omega)
    (Q0RosterConsume.consume B prior [q0148]
      (by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        exact Q0RosterConsume.liftCover hB h148)
      hRem)

theorem cover_from_139_q0151 (B : Nat) (hB : 59642 ≤ B)
    (h151 : Cover (WeightedBound 59642) q0151)
    (hRem : ∀ p ∈ rem151, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66.raw11_cover_from_140 B (by omega)
    (Q0RosterConsume.consume B prior [q0151]
      (by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        exact Q0RosterConsume.liftCover hB h151)
      hRem)

theorem cover_from_138 (B : Nat) (hB : 59642 ≤ B)
    (h148 : Cover (WeightedBound 6164) q0148)
    (h151 : Cover (WeightedBound 59642) q0151)
    (hRem : ∀ p ∈ remBoth, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66.raw11_cover_from_140 B (by omega)
    (Q0RosterConsume.consume B prior [q0148,q0151]
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl
        · exact Q0RosterConsume.liftCover (by omega) h148
        · exact Q0RosterConsume.liftCover hB h151)
      hRem)

#check code148
#check code151
#check distinct_parents
#check member148
#check member151
#check census
#check remove_append
#check remove_comm
#check after148_then151
#check after151_then148
#check cover_from_139_q0148
#check cover_from_139_q0151
#check cover_from_138
#print axioms code148
#print axioms code151
#print axioms distinct_parents
#print axioms member148
#print axioms member151
#print axioms census
#print axioms remove_append
#print axioms remove_comm
#print axioms after148_then151
#print axioms after151_then148
#print axioms cover_from_139_q0148
#print axioms cover_from_139_q0151
#print axioms cover_from_138
end BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix
