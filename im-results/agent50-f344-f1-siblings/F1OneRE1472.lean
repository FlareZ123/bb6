import F1CompressedFamily
namespace BB6.Agent50F344F1.OneRE1472
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := CompressedFamily.table 19
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := CompressedFamily.never19 m hm
#print axioms never
end BB6.Agent50F344F1.OneRE1472
