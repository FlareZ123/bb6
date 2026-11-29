import Raw11Extra66AfterExtra29
import Agent5Raw11Extra61
import Agent5Raw11Extra69
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Batched successor to the source-accepted Raw11 299→146 interface.

The two exact six-hole parents are the Raw11 Extra61 and Extra69 tables
from raw11-route.json.  Their original-source Covers are independently
accepted in run 46245234836 (bounds 300 and 181 respectively).  This module
checks both literal encodings, both generated-source identities, membership
in the exact 146-entry predecessor, and the joint 146→144 census.

The resulting Raw11 interface remains conditional on the 144 residual
parent Covers; it is not a Canonical38 decrement or a BB(6) upper bound.
-/
namespace BB6.Agent44Raw11Extra61And69AfterExtra66
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

def parent61 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | _,_ => none

def parent69 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | _,_ => none

def prior : List PartialMachine :=
  BB6.Agent44Raw11Extra66AfterExtra29.remaining
def closed : List PartialMachine := [parent61, parent69]
def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

theorem literal_code_61 : tableCode parent61 = 26601022279348840 := by
  decide +kernel

theorem literal_code_69 : tableCode parent69 = 26601439933477990 := by
  decide +kernel

theorem parent61_matches_source : parent61 = BB6.Agent5Raw11Extra61.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem parent69_matches_source : parent69 = BB6.Agent5Raw11Extra69.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem member61_in_146 : parent61 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent61) = true := by
    decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem member69_in_146 : parent69 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent69) = true := by
    decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem remaining_census :
    (prior.length, remaining.length) = (146,144) := by
  decide +kernel

theorem parent61_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent61 := by
  rw [parent61_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra61.cover

theorem parent69_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent69 := by
  rw [parent69_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra69.cover

theorem raw11_cover_from_144 (B : Nat) (hB : 4663 ≤ B)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra66AfterExtra29.raw11_cover_from_146 B hB
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp only [closed, List.mem_cons, List.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact parent61_cover B hB
        · exact parent69_cover B hB)
      hRemaining)

#check literal_code_61
#check literal_code_69
#check parent61_matches_source
#check parent69_matches_source
#check member61_in_146
#check member69_in_146
#check remaining_census
#check parent61_cover
#check parent69_cover
#check raw11_cover_from_144

#print axioms literal_code_61
#print axioms literal_code_69
#print axioms parent61_matches_source
#print axioms parent69_matches_source
#print axioms member61_in_146
#print axioms member69_in_146
#print axioms remaining_census
#print axioms parent61_cover
#print axioms parent69_cover
#print axioms raw11_cover_from_144
end BB6.Agent44Raw11Extra61And69AfterExtra66
