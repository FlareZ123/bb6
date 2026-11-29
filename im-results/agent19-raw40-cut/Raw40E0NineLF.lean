import Raw40E0Eight
import Raw40A0LEE00LFExact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent19Raw40.E0NineLF
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- The source-accepted E0Eight bank plus the exact A1=0LE/E0=0LF child. -/
def closed : List PartialMachine :=
  E0Eight.closed ++ [Raw40A0LEE00LF.p]

/-- Every closed child is universally bounded by the accepted E0Eight
    threshold; the new 0LF child has the sharper exact bound 2214. -/
theorem all_quotient : ∀ p ∈ closed, ∀ m,
    TNFQuotientCompatible p m → WeightedBound 9475 m := by
  intro p hp m hm
  rcases List.mem_append.mp hp with h | h
  · exact E0Eight.all_quotient p h m hm
  · have hp' : p = Raw40A0LEE00LF.p := by simpa using h
    subst p
    intro n d hn hd
    exact Nat.le_trans (Raw40A0LEE00LF.all_quotient m hm n d hn hd) (by decide)

def prune (frontier : List (List Move × PartialMachine)) :
    List (List Move × PartialMachine) :=
  BB6.Agent19FrontierPrune.prune E0Four.equalTable closed frontier

/-- The nine-child refinement preserves every machine not already bounded. -/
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
end BB6.Agent19Raw40.E0NineLF
