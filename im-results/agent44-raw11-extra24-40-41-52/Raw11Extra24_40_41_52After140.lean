import Raw11Extra61And69AfterExtra66
import Q0RosterConsume
import Agent5Raw11Extra24
import Agent5Raw11Extra40
import Agent5Raw11Extra41
import Agent5Raw11Extra52

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent44Raw11Extra24_40_41_52After140
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

def parent24 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | _,_ => none

theorem literal_code_24 : tableCode parent24 = 26318061297932584 := by decide +kernel

def parent40 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | _,_ => none

theorem literal_code_40 : tableCode parent40 = 26599351353916456 := by decide +kernel

def parent41 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | _,_ => none

theorem literal_code_41 : tableCode parent41 = 26599351662832232 := by decide +kernel

def parent52 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | _,_ => none

theorem literal_code_52 : tableCode parent52 = 26600186662174760 := by decide +kernel

theorem parent24_matches_source : parent24 = BB6.Agent5Raw11Extra24.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent40_matches_source : parent40 = BB6.Agent5Raw11Extra40.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent41_matches_source : parent41 = BB6.Agent5Raw11Extra41.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)
theorem parent52_matches_source : parent52 = BB6.Agent5Raw11Extra52.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem parent24_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent24 := by
  rw [parent24_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra24.cover

theorem parent40_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent40 := by
  rw [parent40_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra40.cover

theorem parent41_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent41 := by
  rw [parent41_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra41.cover

theorem parent52_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent52 := by
  rw [parent52_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra52.cover

def prior : List PartialMachine := BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66.remaining
def closed : List PartialMachine := [parent24, parent40, parent41, parent52]
def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

theorem member24_in_140 : parent24 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent24) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem member40_in_140 : parent40 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent40) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem member41_in_140 : parent41 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent41) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem member52_in_140 : parent52 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent52) = true := by decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem remaining_census : (prior.length, remaining.length) = (140,136) := by decide +kernel

theorem closed_codes_nodup : (closed.map tableCode).Nodup := by decide +kernel

theorem raw11_cover_from_136 (B : Nat) (hB : 4663 ≤ B)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66.raw11_cover_from_140 B hB
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp [closed] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact parent24_cover B hB
        · exact parent40_cover B hB
        · exact parent41_cover B hB
        · exact parent52_cover B hB
      ) hRemaining)

#check literal_code_24
#print axioms literal_code_24
#check literal_code_40
#print axioms literal_code_40
#check literal_code_41
#print axioms literal_code_41
#check literal_code_52
#print axioms literal_code_52
#check member24_in_140
#print axioms member24_in_140
#check member40_in_140
#print axioms member40_in_140
#check member41_in_140
#print axioms member41_in_140
#check member52_in_140
#print axioms member52_in_140
#check remaining_census
#print axioms remaining_census
#check closed_codes_nodup
#print axioms closed_codes_nodup
#check parent24_matches_source
#print axioms parent24_matches_source
#check parent40_matches_source
#print axioms parent40_matches_source
#check parent41_matches_source
#print axioms parent41_matches_source
#check parent52_matches_source
#print axioms parent52_matches_source
#check parent24_cover
#print axioms parent24_cover
#check parent40_cover
#print axioms parent40_cover
#check parent41_cover
#print axioms parent41_cover
#check parent52_cover
#print axioms parent52_cover
#check raw11_cover_from_136
#print axioms raw11_cover_from_136
end BB6.Agent44Raw11Extra24_40_41_52After140
