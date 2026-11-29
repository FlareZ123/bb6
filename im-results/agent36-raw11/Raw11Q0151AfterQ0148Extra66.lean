import Raw11Q0148AfterExtra66
import Q0151FullCover
import Q0RosterConsume

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Optional next Raw11 composition after the Extra29→Extra66→q0-148 chain.

The q0-151 one-hole table is already covered by the independently
source-accepted original-machine theorem
`BB6.Agent5Q0151FullCover.cover` (CI 46160692221).  Reuse that theorem
directly instead of rebuilding the generated `Agent5Q0Coarse151` parent
module from its 64 recovery shards.  The literal table code and membership
in the 145-entry predecessor are checked in the kernel below.

This removes exactly one residual from the 145-entry list, yielding 144.
It remains conditional on source acceptance of the q0-148/Extra66 chain
and Covers for all 144 remaining parents.  No global Raw11 or Canonical37
decrement is claimed.
-/
namespace BB6.Agent36Raw11Q0151AfterQ0148Extra66
open BB6Coverage BB6.Agent13BlankDelay

/-- Exact q0-151 F0-open table from the accepted original-source proof. -/
def parent : PartialMachine := BB6.Agent5Q0151FullCover.table

def prior : List PartialMachine :=
  BB6.Agent36Raw11Q0148AfterExtra66.remaining

def closed : List PartialMachine := [parent]
def remaining : List PartialMachine := Q0RosterConsume.removeCovered prior closed

/-- Base-26 encoding of 1RB1LC_1RC0RD_0LA1RD_1RB0RE_1LC1RF_---0RC. -/
theorem literal_code :
    BB6.Agent47PhaseFrontier.tableCode parent = 27166526382622597 := by
  decide +kernel

theorem member_in_145 : parent ∈ prior := by
  have h : prior.any (fun q => Q0ExhaustiveTree.sameTable q parent) = true := by
    decide +kernel
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  exact (Q0ExhaustiveTree.sameTable_sound he) ▸ hq

theorem remaining_census :
    (prior.length, remaining.length) = (145,144) := by
  decide +kernel

/-- The q0-151 one-hole Cover is stronger than the 59642 coarse bound:
    it proves nonhalting for every completion, hence every weighted bound. -/
theorem parent_cover (B : Nat) : Cover (WeightedBound B) parent :=
  BB6.Agent5Q0151FullCover.cover B

theorem raw11_cover_from_144 (B : Nat) (hB : 6164 ≤ B)
    (hRemaining : ∀ p ∈ remaining, ∀ m, compatible p m → WeightedBound B m) :
    Cover (WeightedBound B) BB6.Agent47Raw11Route.parent :=
  BB6.Agent36Raw11Q0148AfterExtra66.raw11_cover_from_145 B hB
    (Q0RosterConsume.consume B prior closed
      (by
        intro p hp
        simp only [closed, List.mem_singleton] at hp
        subst p
        exact parent_cover B)
      hRemaining)

#check literal_code
#check member_in_145
#check remaining_census
#check parent_cover
#check raw11_cover_from_144

#print axioms literal_code
#print axioms member_in_145
#print axioms remaining_census
#print axioms parent_cover
#print axioms raw11_cover_from_144

end BB6.Agent36Raw11Q0151AfterQ0148Extra66
