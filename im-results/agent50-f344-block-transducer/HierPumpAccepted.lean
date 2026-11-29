import HierPumpW2048
import HierPumpGrowth

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

theorem pump_hier_summary : Good table 2048 pumpSummary :=
  BB6.Agent50HierBlock.Pump.bankGood2048 0 pumpSummary (by decide)

/-- Every completion of F344 is nonhalting once its authentic blank
orbit is source-certified into the translated pump window. -/
theorem f344_never_of_entry
    (L : List Bool)
    (first : EqExec ⟨0,[],[]⟩ (pumpFamily 1 pumpWindow pumpWord L 0))
    (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_eq_growth (fun k => pumpFamily 1 pumpWindow pumpWord L k)
    first (fun k => pump_family_step pump_hier_summary L k) m hm

theorem padded_period (L : List Bool) :
    run0 table pumpPeriod ⟨1,pumpWindow++L,List.replicate 1895 false⟩ =
      some ⟨1,(pumpWindow++pumpWord)++L,List.replicate 355 false⟩ :=
  padded_period_of_summary pump_hier_summary L

#print axioms pump_hier_summary
#print axioms padded_period
#print axioms f344_never_of_entry
end BB6.Agent50F344Finite
