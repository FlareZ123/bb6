import Raw40E0Four
import Raw40A0LEE01REExact

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw40.E0Five
open BB6Coverage BB6.Agent47CanonicalFrontier

/-- The four source-accepted E0 cylinders plus the exact A1=0LE, E0=1RE
    cylinder. Their common weighted bound is 9475. -/
def closed : List PartialMachine :=
  Raw40E0Four.closed ++ [Raw40A0LEE01RE.p]

theorem all_quotient : ∀ p ∈ closed, ∀ m,
    TNFQuotientCompatible p m → WeightedBound 9475 m := by
  intro p hp m hm
  rcases List.mem_append.mp hp with h | h
  · have hb := Raw40E0Four.all_quotient p h m hm
    intro n d hn hd
    exact Nat.le_trans (hb n d hn hd) (by decide)
  · have hp' : p = Raw40A0LEE01RE.p := by simpa using h
    subst p
    exact Raw40A0LEE01RE.all_quotient m hm

def prune (frontier : List (List Move × PartialMachine)) :
    List (List Move × PartialMachine) :=
  frontier.filter fun e => !(closed.any (Raw40E0Four.equalTable e.2))

/-- Five exact E0 child bounds splice into any canonical frontier. -/
theorem prune_sound (B : Nat) (hB : 9475 ≤ B)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨
      ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨
      ∃ e ∈ prune frontier, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e, he, hq⟩
  · exact Or.inl hb
  · by_cases hh : closed.any (Raw40E0Four.equalTable e.2) = true
    · obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp hh
      have eq := Raw40E0Four.equalTable_sound e.2 p heq
      left
      intro n d hn hd
      exact Nat.le_trans (all_quotient p hp m (eq ▸ hq) n d hn hd) hB
    · exact Or.inr ⟨e, by simp [prune, he, hh], hq⟩

#print axioms all_quotient
#print axioms prune_sound
end BB6.Agent19Raw40.E0Five
