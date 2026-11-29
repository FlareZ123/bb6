import Raw40E1Eighteen
import Raw40E1Twenty

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40E1ThirtyEight
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent47CanonicalFrontier
open BB6.Agent42Raw40E1EighteenCount BB6.Agent42Raw40E1TwentyCount

/-- Compose two disjoint exact literal-certificate rosters. The single 1RE/0LE
    cylinder is still present in remainingAll. -/
theorem local_refined (m : Machine) (hm : TNFQuotientCompatible BB6.Agent19Raw40.parent m) :
    WeightedBound 41678 m ∨ ∃ e ∈ remainingAll, TNFQuotientCompatible e.2 m := by
  apply BB6.Agent42Raw40E1Twenty.prune_sound 41678 (by decide) remaining m
  rcases BB6.Agent42Raw40E1Eighteen.local_refined m hm with h | h
  · exact Or.inl (fun n d hn hd => Nat.le_trans (h n d hn hd) (by decide))
  · exact Or.inr h

#print axioms local_refined
end BB6.Agent42Raw40E1ThirtyEight
