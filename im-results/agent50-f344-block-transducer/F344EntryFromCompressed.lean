import CompressedAnchorEndpoint
import F344Suffix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller

/-- The source-checked compressed anchor and the independently generated
    suffix must name the same exact closed frontier, including the sentinel. -/
theorem anchor_reaches_frontier0 : EqExec ⟨0,[],[]⟩ frontier0 := by
  have hs : compressedAnchorSuffix = Phase0.initialBits := by decide
  unfold frontier0
  rw [← hs]
  exact compressed_anchor_entry

theorem blank_to_pump :
    EqExec ⟨0,[],[]⟩ (pumpFamily 1 pumpWindow pumpWord entryPumpTail 0) :=
  eqExec_compose anchor_reaches_frontier0 frontier_to_pump

theorem f344_never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  f344_never_from_frontier anchor_reaches_frontier0 m hm

#print axioms anchor_reaches_frontier0
#print axioms blank_to_pump
#print axioms f344_never

end BB6.Agent50F344Finite
