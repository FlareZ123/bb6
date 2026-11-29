import Raw11Extra29After148
import Agent5Raw11Extra66
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Exact chained successor to the source-accepted Raw11 299→147 interface.

This consumes the literal Extra66 parent
`1RB1LB_1RC1LC_0LA1LD_------_------_------`
from the 147-entry remainder left by the accepted Extra29 consumer.
The exact 147→146 census and source identity are kernel checked.
-/
namespace BB6.Agent44Raw11Extra66AfterExtra29
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

def parent : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | _,_ => none

def prior : List PartialMachine := BB6.Agent44Raw11Extra29After148.remaining
def closed : List PartialMachine := [parent]
def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

theorem literal_code : tableCode parent = 26601231415329192 := by
  decide +kernel

theorem parent_matches_source : parent = BB6.Agent5Raw11Extra66.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem member_in_147 : parent ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent) = true := by
    decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem remaining_census :
    (prior.length, remaining.length) = (147,146) := by
  decide +kernel

theorem parent_cover (B : Nat) (hB : 4663 ≤ B) :
    Cover (WeightedBound B) parent := by
  rw [parent_matches_source]
  exact Q0RosterConsume.liftCover (by omega) BB6.Agent5Raw11Extra66.cover

theorem raw11_cover_from_146 (B : Nat) (hB : 4663 ≤ B)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra29After148.raw11_cover_from_147 B hB
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp only [closed, List.mem_singleton] at hp
        subst p
        exact parent_cover B hB)
      hRemaining)

#print axioms literal_code
#print axioms parent_matches_source
#print axioms member_in_147
#print axioms remaining_census
#print axioms parent_cover
#print axioms raw11_cover_from_146
end BB6.Agent44Raw11Extra66AfterExtra29
