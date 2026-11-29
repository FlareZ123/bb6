import Raw40E0Eight
import Raw40A0LEE00RCAll
import Raw40A0LEE01LBAll
import Raw40A0LEE00LBAll
import Raw40A0LEE01RDAll
import Raw40A0LEE01RCAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent19Raw40.E0Thirteen
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- Thirteen candidate E0 child Covers at the common ten-family frontier bound. -/
def closed : List PartialMachine :=
  E0Eight.closed ++ [Raw40A0LEE00RC.p, Raw40A0LEE01LB.p,
    Raw40A0LEE00LB.p, Raw40A0LEE01RD.p, Raw40A0LEE01RC.p]

theorem all_quotient : ∀ p ∈ closed, ∀ m,
    TNFQuotientCompatible p m → WeightedBound 20041 m := by
  intro p hp m hm
  rcases List.mem_append.mp hp with h | h
  · intro n d hn hd
    exact Nat.le_trans (E0Eight.all_quotient p h m hm n d hn hd) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · intro n d hn hd
      exact Nat.le_trans (Raw40A0LEE00RC.all_quotient m hm n d hn hd) (by decide)
    · exact Raw40A0LEE01LB.all_quotient m hm
    · intro n d hn hd
      exact Nat.le_trans (Raw40A0LEE00LB.all_quotient m hm n d hn hd) (by decide)
    · intro n d hn hd
      exact Nat.le_trans (Raw40A0LEE01RD.all_quotient m hm n d hn hd) (by decide)
    · intro n d hn hd
      exact Nat.le_trans (Raw40A0LEE01RC.all_quotient m hm n d hn hd) (by decide)

def prune (frontier : List (List Move × PartialMachine)) :
    List (List Move × PartialMachine) :=
  BB6.Agent19FrontierPrune.prune E0Four.equalTable closed frontier

/-- Thirteen candidate E0 child bounds splice into any canonical frontier. -/
theorem prune_sound (B : Nat) (hB : 20041 ≤ B)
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
#print axioms prune_sound
end BB6.Agent19Raw40.E0Thirteen
