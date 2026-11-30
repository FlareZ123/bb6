import Raw140482Pump
import BlockFARBridge
namespace BB6.Agent15.Raw140482PumpCover
open BB6Coverage
def p : PartialMachine := BB6BlockFAR.partialTable Raw140482Pump.machine
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  BB6BlockFAR.transfer_never Raw140482Pump.machine m hm Raw140482Pump.forever
#print axioms never
end BB6.Agent15.Raw140482PumpCover
