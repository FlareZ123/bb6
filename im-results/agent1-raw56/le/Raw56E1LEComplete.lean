import Raw56E1LEAfter0LA
import Raw56LE1RCFull

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.E1LEComplete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit
open BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent50TNFPilot
open BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE BB6.Agent11Raw56.E1LE

theorem eq1RC : BB6.Agent11Raw56.LE1RCFull.p = one1RC :=
  sameTable_sound (by decide)

theorem all_quotient (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 9000000000 m := by
  rcases BB6.Agent4Raw56.E1LE.sound1_closed m hm with hb | hc
  · exact hb
  · have h := BB6.Agent11Raw56.LE1RCFull.all_quotient m (eq1RC.symm ▸ hc)
    exact fun k d hk hd => Nat.le_trans (h k d hk hd) (by decide)

theorem cover : Cover (WeightedBound 9000000000) p :=
  .leaf _ (fun m hm => all_quotient m (compatible_quotient hm))

#print axioms eq1RC
#print axioms all_quotient
#print axioms cover
end BB6.Agent11Raw56.E1LEComplete
