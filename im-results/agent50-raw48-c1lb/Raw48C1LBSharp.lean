import Raw48C1LBData
import Raw48C1LBAttain

namespace BB6.Agent50Raw48C1LB
open BB6Coverage BB6.Agent13BlankDelay

theorem exact_weighted_maximum (B : Nat) :
    (∀ m, compatible parent m → WeightedBound B m) ↔ 188 ≤ B := by
  constructor
  · exact lower_bound B
  · intro hB m hm n d hh hd
    exact Nat.le_trans (all_completions m hm n d hh hd) hB

#print axioms exact_weighted_maximum
end BB6.Agent50Raw48C1LB
