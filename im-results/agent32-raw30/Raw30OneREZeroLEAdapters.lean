import Raw30OneREZeroLECounter
namespace BB6.Agent32Raw30OneREZeroLEAdapters
open BB6Coverage
namespace RA
def table : PartialMachine := BB6.Agent32Raw30OneREZeroLE.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32Raw30OneREZeroLE.never false m hm
end RA
namespace RB
def table : PartialMachine := BB6.Agent32Raw30OneREZeroLE.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32Raw30OneREZeroLE.never true m hm
end RB
end BB6.Agent32Raw30OneREZeroLEAdapters
