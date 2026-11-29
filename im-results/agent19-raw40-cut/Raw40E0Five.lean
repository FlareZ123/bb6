import Raw40E0Four
import Raw40A0LEE01REExact
import Raw40FrontierPrune

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent19Raw40.E0Five
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- The four source-accepted E0 cylinders plus the exact A1=0LE, E0=1RE
    cylinder. Their common weighted bound is 9475. -/
def closed : List PartialMachine :=
  E0Four.closed ++ [Raw40A0LEE01RE.p]

theorem all_quotient : ∀ p ∈ closed, ∀ m,
    TNFQuotientCompatible p m → WeightedBound 9475 m := by
  intro p hp m hm
  rcases List.mem_append.mp hp with h | h
  · have hb := E0Four.all_quotient p h m hm
    intro n d hn hd
    exact Nat.le_trans (hb n d hn hd) (by decide)
  · have hp' : p = Raw40A0LEE01RE.p := by simpa using h
    subst p
    exact Raw40A0LEE01RE.all_quotient m hm

def prune (frontier : List (List Move × PartialMachine)) :
    List (List Move × PartialMachine) :=
  BB6.Agent19FrontierPrune.prune E0Four.equalTable closed frontier

/-- Five exact E0 child bounds splice into any canonical frontier. -/
theorem prune_sound (B : Nat) (hB : 9475 ≤ B)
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
end BB6.Agent19Raw40.E0Five
