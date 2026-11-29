import Raw23Known
import R4Graft
import CryptidGraft
namespace BB6.Agent35Raw23
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent1Raw23

/-- Source consumer: all previously accepted r4/r6 parent siblings, not just the two halt leaves. -/
theorem refinement_with_source (T : Nat) (hT : 1000 ≤ T)
    (hrest : ∀ e ∈ remaining, ∀ m, compatible e.2 m → WeightedBound T m)
    (m : Machine) (hm : compatible parent m) : WeightedBound T m := by
  exact refinement_with_known T hT
    ((BB6.Agent47R4Graft.r4_exact_weighted_threshold T).mpr (by omega))
    ((BB6.Agent50CryptidGraft.r6_exact_weighted_threshold T).mpr (by omega))
    hrest m hm
#print axioms refinement_with_source
end BB6.Agent35Raw23
