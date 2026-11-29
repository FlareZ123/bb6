import Raw40E0Fourteen
import Raw40A0LEE01RFAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent19Raw40.E0Fifteen
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- Candidate closed bank; its full original-source dependency audit is pending. -/
def closed : List PartialMachine :=
  E0Fourteen.closed ++ [Raw40A0LEE01RF.p]

theorem all_quotient : ∀ p ∈ closed, ∀ m,
    TNFQuotientCompatible p m → WeightedBound 20938 m := by
  intro p hp m hm
  rcases List.mem_append.mp hp with h | h
  · exact E0Fourteen.all_quotient p h m hm
  · have hp' : p = Raw40A0LEE01RF.p := by simpa using h
    subst p
    intro n d hn hd
    exact Nat.le_trans (Raw40A0LEE01RF.all_quotient m hm n d hn hd) (by decide)

theorem sharp : ∀ B < 20938, ∃ p ∈ closed, ∃ m,
    compatible p m ∧ ¬ WeightedBound B m := by
  intro B hB
  obtain ⟨p,hp,m,hm,hbad⟩ := E0Fourteen.sharp B hB
  exact ⟨p, List.mem_append.mpr (Or.inl hp),m,hm,hbad⟩

def prune (frontier : List (List Move × PartialMachine)) :
    List (List Move × PartialMachine) :=
  BB6.Agent19FrontierPrune.prune E0Four.equalTable closed frontier

theorem prune_sound (B : Nat) (hB : 20938 ≤ B)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨
      ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨
      ∃ e ∈ prune frontier, TNFQuotientCompatible e.2 m := by
  exact BB6.Agent19FrontierPrune.sound E0Four.equalTable E0Four.equalTable_sound
    closed TNFQuotientCompatible (WeightedBound B)
    (fun p hp m hm n d hn hd => Nat.le_trans (all_quotient p hp m hm n d hn hd) hB)
    frontier m h

#print axioms all_quotient
#print axioms sharp
#print axioms prune_sound
end BB6.Agent19Raw40.E0Fifteen
