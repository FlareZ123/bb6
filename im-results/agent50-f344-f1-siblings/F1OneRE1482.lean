import F1CounterFamily
namespace BB6.Agent50F344F1.OneRE1482
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := CounterFamily.table 19
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := CounterFamily.never19 m hm
#print axioms never
end BB6.Agent50F344F1.OneRE1482
