import Raw40E1TwentyCount

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1ShardCore
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount

/-- Exact table filtering, independent of the way the certified roster was partitioned. -/
def pruneWith (roster : List PartialMachine) (frontier : List (List Move × PartialMachine)) :
    List (List Move × PartialMachine) :=
  frontier.filter fun e => !(roster.any (equalTable e.2))

theorem prune_sound (roster : List PartialMachine) (C B : Nat) (hB : C ≤ B)
    (hc : ∀ p ∈ roster, ∀ m, TNFQuotientCompatible p m → WeightedBound C m)
    (frontier : List (List Move × PartialMachine)) (m : Machine)
    (h : WeightedBound B m ∨ ∃ e ∈ frontier, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ pruneWith roster frontier, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hh : roster.any (equalTable e.2) = true
    · obtain ⟨p,hp,heq⟩ := List.any_eq_true.mp hh
      have eq := equalTable_sound e.2 p heq
      left
      intro n d hn hd
      exact Nat.le_trans (hc p hp m (eq ▸ hq) n d hn hd) hB
    · exact Or.inr ⟨e,by simp [pruneWith,he,hh],hq⟩

#print axioms prune_sound
end BB6.Agent42Raw40E1ShardCore
