import Raw112Canonical38AfterRaw39
import Raw15Base
import Raw26Base
import Raw19Base
import Raw21Base
import Raw17Base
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

def raw19_count38 : Nat :=
  (BB6.Agent10Raw112Canonical38AfterRaw39.roster38.filter
    (fun e => sameTable e.2 BB6.Agent1Raw19.parent)).length

def raw21_count38 : Nat :=
  (BB6.Agent10Raw112Canonical38AfterRaw39.roster38.filter
    (fun e => sameTable e.2 BB6.Agent1Raw21.parent)).length

theorem raw19_absent_or_unique : raw19_count38 = 0 ∨ raw19_count38 = 1 := by
  decide

theorem raw21_absent_or_unique : raw21_count38 = 0 ∨ raw21_count38 = 1 := by
  decide

#eval raw19_count38
#eval raw21_count38
#print axioms raw19_absent_or_unique
#print axioms raw21_absent_or_unique

def raw17_count38 : Nat :=
  (BB6.Agent10Raw112Canonical38AfterRaw39.roster38.filter
    (fun e => sameTable e.2 BB6.Agent1Raw17.parent)).length

theorem raw17_absent_or_unique : raw17_count38 = 0 ∨ raw17_count38 = 1 := by
  decide

#eval raw17_count38
#print axioms raw17_absent_or_unique
end BB6.Agent1MultiparentCanonical38Membership
