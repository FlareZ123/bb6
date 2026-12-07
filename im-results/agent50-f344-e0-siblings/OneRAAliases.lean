import OneRASweepPair
import OneRAPair
import OneRAFrontierPair
import OneRA23450
import OneRA257Pair
import OneRA264Pair
import OneRA34324

namespace BB6.Agent50OneRAAliases
open BB6Coverage

namespace Leaf3450
def table : PartialMachine := BB6.Agent50OneRASweepPair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRASweepPair.never false m hm
#print axioms never
end Leaf3450

namespace Leaf10718
def table : PartialMachine := BB6.Agent50OneRAPair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRAPair.never false m hm
#print axioms never
end Leaf10718

namespace Leaf11784
def table : PartialMachine := BB6.Agent50OneRAFrontierPair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRAFrontierPair.never false m hm
#print axioms never
end Leaf11784

namespace Leaf11879
def table : PartialMachine := BB6.Agent50OneRAFrontierPair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRAFrontierPair.never true m hm
#print axioms never
end Leaf11879

namespace Leaf12307
def table : PartialMachine := BB6.Agent50OneRAPair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRAPair.never true m hm
#print axioms never
end Leaf12307

namespace Leaf23425
def table : PartialMachine := BB6.Agent50OneRASweepPair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRASweepPair.never true m hm
#print axioms never
end Leaf23425

namespace Leaf23450
def table : PartialMachine := BB6.Agent50OneRA23450.table
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRA23450.never m hm
#print axioms never
end Leaf23450

namespace Leaf25711
def table : PartialMachine := BB6.Agent50OneRA257Pair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRA257Pair.never false m hm
#print axioms never
end Leaf25711

namespace Leaf25991
def table : PartialMachine := BB6.Agent50OneRA257Pair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRA257Pair.never true m hm
#print axioms never
end Leaf25991

namespace Leaf26414
def table : PartialMachine := BB6.Agent50OneRA264Pair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRA264Pair.never false m hm
#print axioms never
end Leaf26414

namespace Leaf26415
def table : PartialMachine := BB6.Agent50OneRA264Pair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRA264Pair.never true m hm
#print axioms never
end Leaf26415

namespace Leaf34324
def table : PartialMachine := BB6.Agent50OneRA34324.table
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent50OneRA34324.never m hm
#print axioms never
end Leaf34324
end BB6.Agent50OneRAAliases
