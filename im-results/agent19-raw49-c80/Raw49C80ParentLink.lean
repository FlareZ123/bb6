import Raw49C80Weighted
import Raw49Canonical37Membership

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent19Raw49C80ParentLink
open BB6Coverage
open BB6.Agent19Raw49C80
open BB6.Agent19Raw49Canonical37Membership

/-- The exact C80 one-hole table refines the exact Raw49 parent path. -/
theorem c80_extends_p49 :
    ∀ s, p49 s = none ∨ p49 s = table s := by decide

/-- The local C80 leaf's weighted interface, ready for the Raw49 parent join. -/
theorem c80_weighted (m : Machine) (hm : compatible table m) :
    WeightedBound 7014 m :=
  BB6.Agent19Raw49C80.weighted m hm

#print axioms c80_extends_p49
#print axioms c80_weighted
#print axioms BB6.Agent19Raw49Canonical37Membership.p49_count37
#print axioms BB6.Agent19Raw49C80.opaqueTail
end BB6.Agent19Raw49C80ParentLink
