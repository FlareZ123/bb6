import Raw30OneREOneLETernary
namespace BB6.Agent32Raw30OneREOneLEAdapters
open BB6Coverage
namespace R3
def table : PartialMachine := BB6.Agent32Raw30OneREOneLETernary.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32Raw30OneREOneLETernary.never false m hm
end R3
namespace R4
def table : PartialMachine := BB6.Agent32Raw30OneREOneLETernary.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent32Raw30OneREOneLETernary.never true m hm
end R4
end BB6.Agent32Raw30OneREOneLEAdapters
