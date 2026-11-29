import Raw112Canonical38AfterRaw39
import Raw15Base
import Raw26Base
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent1MultiparentCanonical38Membership
open BB6.Agent31FourHoleRoster
theorem raw15_count38 :
    (BB6.Agent10Raw112Canonical38AfterRaw39.roster38.filter
      (fun e => sameTable e.2 BB6.Agent1Raw15.parent)).length = 1 := by
  decide
theorem raw26_count38 :
    (BB6.Agent10Raw112Canonical38AfterRaw39.roster38.filter
      (fun e => sameTable e.2 BB6.Agent1Raw26.parent)).length = 1 := by
  decide
#print axioms raw15_count38
#print axioms raw26_count38
end BB6.Agent1MultiparentCanonical38Membership
