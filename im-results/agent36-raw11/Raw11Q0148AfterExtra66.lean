import Raw11Extra66AfterExtra29
import Agent5Q0Coarse148
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Candidate third Raw11 successor: consume q0-148 from the 146-entry remainder
left by the Extra29→Extra66 chain.  This is a local Raw11 146→145 reduction,
not a Canonical38 decrement.  The theorem is conditional on source acceptance
of the q0-148 parent Cover and the Extra66 chain.
-/
namespace BB6.Agent36Raw11Q0148AfterExtra66
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47PhaseFrontier (tableCode)

def q0148 : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def prior : List PartialMachine := BB6.Agent44Raw11Extra66AfterExtra29.remaining
def closed : List PartialMachine := [q0148]
def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

theorem literal_code : tableCode q0148 = 27168822759015208 := by
  decide +kernel

theorem parent_matches_source : q0148 = BB6.Agent5Q0Coarse148.parent :=
  BB6.Agent47PhaseFrontier.sameTable_sound (by decide +kernel)

theorem member_in_146 : q0148 ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q q0148) = true := by
    decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem remaining_census :
    (prior.length, remaining.length) = (146,145) := by
  decide +kernel

theorem parent_cover (B : Nat) (hB : 6164 ≤ B) :
    Cover (WeightedBound B) q0148 := by
  rw [parent_matches_source]
  exact Q0RosterConsume.liftCover hB BB6.Agent5Q0Coarse148.cover

theorem raw11_cover_from_145 (B : Nat) (hB : 6164 ≤ B)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent44Raw11Extra66AfterExtra29.raw11_cover_from_146 B (by omega)
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp only [closed, List.mem_singleton] at hp
        subst p
        exact parent_cover B hB)
      hRemaining)

#check literal_code
#check parent_matches_source
#check member_in_146
#check remaining_census
#check parent_cover
#check raw11_cover_from_145

#print axioms literal_code
#print axioms parent_matches_source
#print axioms member_in_146
#print axioms remaining_census
#print axioms parent_cover
#print axioms raw11_cover_from_145
end BB6.Agent36Raw11Q0148AfterExtra66
