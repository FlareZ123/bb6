import Raw11Extra66AfterExtra29
import Agent5Raw11Extra55
import Agent5Raw11Extra61
import Agent5Raw11Extra68
import Agent5Raw11Extra69
import Agent5Raw11Extra77
import Agent5Raw11Extra79
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Six-parent successor to the source-accepted Raw11 299→146 interface.

The exact six-hole parent tables are read from raw11-route.json. Their
original-source Covers are accepted in runs 46238541550 (Extra55/68/77/79)
and 46245234836 (Extra61/69). This module pins each table, checks each
generated-source identity and membership in the exact 146-entry predecessor,
and proves the joint 146→140 census.

The resulting Raw11 interface remains conditional on the 140 residual
parent Covers; it is not a Canonical38 decrement or a BB(6) upper bound.
-/
namespace BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

def parent55 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | _,_ => none

def parent61 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | _,_ => none

def parent68 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def parent69 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | _,_ => none

def parent77 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,3⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | _,_ => none

def parent79 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,1⟩)
  | _,_ => none

def prior : List PartialMachine :=
  BB6.Agent44Raw11Extra66AfterExtra29.remaining
def closed : List PartialMachine :=
  [parent55, parent61, parent68, parent69, parent77, parent79]
def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

theorem literal_code_55 : tableCode parent55 = 26600187588922090 := by decide +kernel
theorem literal_code_61 : tableCode parent61 = 26601022279348840 := by decide +kernel
theorem literal_code_68 : tableCode parent68 = 26601439624562216 := by decide +kernel
theorem literal_code_69 : tableCode parent69 = 26601439933477990 := by decide +kernel
theorem literal_code_77 : tableCode parent77 = 26884189616503464 := by decide +kernel
theorem literal_code_79 : tableCode parent79 = 26884607270632616 := by decide +kernel

theorem parent55_matches_source : parent55 = BB6.Agent5Raw11Extra55.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent61_matches_source : parent61 = BB6.Agent5Raw11Extra61.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent68_matches_source : parent68 = BB6.Agent5Raw11Extra68.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent69_matches_source : parent69 = BB6.Agent5Raw11Extra69.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent77_matches_source : parent77 = BB6.Agent5Raw11Extra77.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent79_matches_source : parent79 = BB6.Agent5Raw11Extra79.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem member55_in_146 : parent55 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent55) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq
theorem member61_in_146 : parent61 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent61) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq
theorem member68_in_146 : parent68 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent68) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq
theorem member69_in_146 : parent69 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent69) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq
theorem member77_in_146 : parent77 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent77) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq
theorem member79_in_146 : parent79 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent79) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem remaining_census :
    (prior.length, remaining.length) = (146,140) := by decide +kernel

theorem parent55_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent55 := by
  rw [parent55_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra55.cover
theorem parent61_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent61 := by
  rw [parent61_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra61.cover
theorem parent68_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent68 := by
  rw [parent68_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra68.cover
theorem parent69_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent69 := by
  rw [parent69_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra69.cover
theorem parent77_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent77 := by
  rw [parent77_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra77.cover
theorem parent79_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent79 := by
  rw [parent79_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra79.cover

theorem raw11_cover_from_140 (B : Nat) (hB : 4663 ≤ B)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra66AfterExtra29.raw11_cover_from_146 B hB
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp only [closed, List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact parent55_cover B hB
        · exact parent61_cover B hB
        · exact parent68_cover B hB
        · exact parent69_cover B hB
        · exact parent77_cover B hB
        · exact parent79_cover B hB)
      hRemaining)

#check literal_code_55
#check literal_code_61
#check literal_code_68
#check literal_code_69
#check literal_code_77
#check literal_code_79
#check parent55_matches_source
#check parent61_matches_source
#check parent68_matches_source
#check parent69_matches_source
#check parent77_matches_source
#check parent79_matches_source
#check member55_in_146
#check member61_in_146
#check member68_in_146
#check member69_in_146
#check member77_in_146
#check member79_in_146
#check remaining_census
#check parent55_cover
#check parent61_cover
#check parent68_cover
#check parent69_cover
#check parent77_cover
#check parent79_cover
#check raw11_cover_from_140

#print axioms literal_code_55
#print axioms literal_code_61
#print axioms literal_code_68
#print axioms literal_code_69
#print axioms literal_code_77
#print axioms literal_code_79
#print axioms parent55_matches_source
#print axioms parent61_matches_source
#print axioms parent68_matches_source
#print axioms parent69_matches_source
#print axioms parent77_matches_source
#print axioms parent79_matches_source
#print axioms member55_in_146
#print axioms member61_in_146
#print axioms member68_in_146
#print axioms member69_in_146
#print axioms member77_in_146
#print axioms member79_in_146
#print axioms remaining_census
#print axioms parent55_cover
#print axioms parent61_cover
#print axioms parent68_cover
#print axioms parent69_cover
#print axioms parent77_cover
#print axioms parent79_cover
#print axioms raw11_cover_from_140
end BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66
