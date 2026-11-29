import ZeroRB1069
import OneRC3001
import OneRDAlt
import ZeroRE889
import OneRF1312
import OneRC3002

namespace BB6.Agent34F344F1.OneRDAudit
open BB6Coverage
namespace Leaf471
def table : PartialMachine := OneRDPair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := OneRDPair.never471 m hm
end Leaf471
namespace Leaf472
def table : PartialMachine := OneRDPair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := OneRDPair.never472 m hm
end Leaf472
namespace Leaf2579
def table : PartialMachine := OneRDAlt.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := OneRDAlt.never2579 m hm
end Leaf2579
namespace Leaf3008
def table : PartialMachine := OneRDAlt.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := OneRDAlt.never3008 m hm
end Leaf3008
#print axioms Leaf471.never
#print axioms Leaf472.never
#print axioms Leaf2579.never
#print axioms Leaf3008.never
#print axioms BB6.Agent34F344F1.ZeroRE889.never
#print axioms BB6.Agent34F344F1.OneRF1312.never
#print axioms BB6.Agent34F344F1.OneRC3002.never
end BB6.Agent34F344F1.OneRDAudit

#print axioms BB6.Agent34F344F1.OneRC3001.never

#print axioms BB6.Agent34F344F1.ZeroRB1069.never
