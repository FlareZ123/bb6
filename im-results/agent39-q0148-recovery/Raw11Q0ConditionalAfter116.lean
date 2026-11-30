import Raw11AdditionalAfter124
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Exact conditional cut on the source-accepted 116-entry Raw11 residual roster.
The literal definitions are generated from raw11-route.json blob 8ccfad3ff43bcbf37d48dfacb0a64fe081d2bb93,
targets[148] and targets[151], not from producer theorem definitions.
Neither q0 parent is needed to compile this conditional interface. A separate
receiving adapter must type the actual imported Covers at these exact tables.
-/
namespace BB6.Agent39Raw11Q0ConditionalAfter116
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

-- Frozen receiving roster targets[148] = 1RB1LC_1RC---_0LA0LD_------_------_------
def q0148 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | _,_ => none

-- Frozen receiving roster targets[151] = 1RB1LC_1RC---_0LA1RD_------_------_------
def q0151 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def prior : List PartialMachine := BB6.Agent44Raw11AdditionalAfter124.remaining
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
    (116,115,115,114) := by decide +kernel

theorem cover_from_115_q0148 (B : Nat) (hB : 6164 ≤ B)
    (h148 : Cover (WeightedBound 6164) q0148)
    (hRem : ∀ p ∈ rem148, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11AdditionalAfter124.cover_from_remaining B (by omega)
    (Q0RosterConsume.consume B prior [q0148]
      (by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        exact Q0RosterConsume.liftCover hB h148)
      hRem)

theorem cover_from_115_q0151 (B : Nat) (hB : 59642 ≤ B)
    (h151 : Cover (WeightedBound 59642) q0151)
    (hRem : ∀ p ∈ rem151, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11AdditionalAfter124.cover_from_remaining B (by omega)
    (Q0RosterConsume.consume B prior [q0151]
      (by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst p
        exact Q0RosterConsume.liftCover hB h151)
      hRem)

theorem cover_from_114 (B : Nat) (hB : 59642 ≤ B)
    (h148 : Cover (WeightedBound 6164) q0148)
    (h151 : Cover (WeightedBound 59642) q0151)
    (hRem : ∀ p ∈ remBoth, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11AdditionalAfter124.cover_from_remaining B (by omega)
    (Q0RosterConsume.consume B prior [q0148,q0151]
      (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl
        · exact Q0RosterConsume.liftCover (by omega) h148
        · exact Q0RosterConsume.liftCover hB h151)
      hRem)

#print axioms code148
#print axioms code151
#print axioms distinct_parents
#print axioms member148
#print axioms member151
#print axioms census
#print axioms cover_from_115_q0148
#print axioms cover_from_115_q0151
#print axioms cover_from_114
end BB6.Agent39Raw11Q0ConditionalAfter116
