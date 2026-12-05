import ZeroLFRecursion
namespace BB6.Agent50ZeroLF5522
open BB6Coverage
def table : PartialMachine := BB6.Agent50ZeroLFPair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent50ZeroLFRecursion.never false m hm
#print axioms never
end BB6.Agent50ZeroLF5522
