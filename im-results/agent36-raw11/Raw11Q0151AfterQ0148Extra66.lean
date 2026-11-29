import Raw11Q0148AfterExtra66
import Agent5Q0Coarse151
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Optional next Raw11 composition after the Extra29→Extra66→q0-148 chain.

Important scope distinction: Q0151FullCover.lean proves a Cover for one
specific one-hole child table. The q0-151 Raw11 residual consumed here is
the larger seven-hole parent, so that child theorem alone cannot replace
the generated parent Cover. The parent still requires the complete
Agent5Q0Coarse151 assembly (or another proof covering every completion).

This module removes that exact seven-hole parent from the 145-entry
remainder, yielding 144. It is conditional on source acceptance of
Agent5Q0Coarse151.cover and the q0-148/Extra66 chain. No global Raw11 or
Canonical37 decrement is claimed.
-/
namespace BB6.Agent36Raw11Q0151AfterQ0148Extra66
open BB6Coverage BB6.Agent13BlankDelay

def parent : PartialMachine := BB6.Agent5Q0Coarse151.parent
def prior : List PartialMachine :=
  BB6.Agent36Raw11Q0148AfterExtra66.remaining
def closed : List PartialMachine := [parent]
def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

theorem member_in_145 : parent ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent) = true := by
    decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem remaining_census :
    (prior.length, remaining.length) = (145,144) := by
  decide +kernel

theorem parent_cover (B : Nat) (hB : 59642 ≤ B) :
    Cover (WeightedBound B) parent :=
  Q0RosterConsume.liftCover hB BB6.Agent5Q0Coarse151.cover

theorem raw11_cover_from_144 (B : Nat) (hB : 59642 ≤ B)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent36Raw11Q0148AfterExtra66.raw11_cover_from_145 B
    (by omega)
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp only [closed, List.mem_singleton] at hp
        subst p
        exact parent_cover B hB)
      hRemaining)

#check member_in_145
#check remaining_census
#check parent_cover
#check raw11_cover_from_144

#print axioms member_in_145
#print axioms remaining_census
#print axioms parent_cover
#print axioms raw11_cover_from_144

end BB6.Agent36Raw11Q0151AfterQ0148Extra66
