import Raw40E0Thirteen
import Raw40A0LEE01LAExact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent19Raw40.E0Fourteen
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier

/-- Candidate bank; source acceptance requires all child dependencies. -/
def closed : List PartialMachine :=
  E0Thirteen.closed ++ [Raw40A0LEE01LA.p]

theorem all_quotient : ∀ p ∈ closed, ∀ m,
    TNFQuotientCompatible p m → WeightedBound 20938 m := by
  intro p hp m hm
  rcases List.mem_append.mp hp with h | h
  · intro n d hn hd
    exact Nat.le_trans (E0Thirteen.all_quotient p h m hm n d hn hd) (by decide)
  · have hp' : p = Raw40A0LEE01LA.p := by simpa using h
    subst p
    exact Raw40A0LEE01LA.all_quotient m hm

/-- The new child attains the common bound, so no smaller bound can
    cover all ordinary compatible completions of this bank. -/
theorem sharp : ∀ B < 20938, ∃ p ∈ closed, ∃ m,
    compatible p m ∧ ¬ WeightedBound B m := by
  intro B hB
  obtain ⟨m, hm, hbad⟩ := Raw40A0LEE01LA.exact_weighted.2 B hB
  exact ⟨Raw40A0LEE01LA.p, by simp [closed], m, hm, hbad⟩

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
end BB6.Agent19Raw40.E0Fourteen
