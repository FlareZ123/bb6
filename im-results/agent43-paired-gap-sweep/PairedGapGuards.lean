import PairedGapGraphEdges
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Dropping the leading gap guard in the C->000 edge permits an
    actual undefined F1, not merely a failure of a chosen grammar.
    Both tails are arbitrary. This is a prepared configuration,
    not a claim about a reachable blank-run configuration. -/
theorem unsafe_C_short_head (v : Variant) (U R : List Bool) :
    run v 8 (rc C ([false,true,true]++U) ([false,false,false]++R)) = none := by
  rfl

/-- The same essential guard in the A->00 edge. -/
theorem unsafe_A_short_head (v : Variant) (U R : List Bool) :
    run v 7 (rc A ([true,false,true,true]++U) ([false,false]++R)) = none := by
  rfl

#print axioms unsafe_C_short_head
#print axioms unsafe_A_short_head
end BB6.Agent43.PairedGapSweep
