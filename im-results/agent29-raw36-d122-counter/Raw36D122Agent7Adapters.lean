import Raw36D122E1Pair
import Raw36D122F1Twin
open BB6Coverage
namespace BB6.Agent29D122Agent7Adapters
namespace E1LE
def table : PartialMachine := BB6.Agent7D122E1Pair.table false
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent7D122E1Pair.never false m h
end E1LE

namespace E1LF
def table : PartialMachine := BB6.Agent7D122E1Pair.table true
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent7D122E1Pair.never true m h
end E1LF

namespace F1Twin
def table : PartialMachine := BB6.Agent7D122F1Twin.table false
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent7D122F1Twin.never false m h
end F1Twin

end BB6.Agent29D122Agent7Adapters
#print axioms BB6.Agent29D122Agent7Adapters.E1LE.never
#print axioms BB6.Agent29D122Agent7Adapters.E1LF.never
#print axioms BB6.Agent29D122Agent7Adapters.F1Twin.never
