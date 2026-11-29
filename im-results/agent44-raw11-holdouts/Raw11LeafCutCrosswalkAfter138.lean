import Raw11Q0148Q0151ConditionalAfterSix
import Agent44Extra11Finite
import Agent44Extra13Hole00
import Agent44Extra14Hole00
import Agent44Extra19Finite
import Agent44Extra19Side
import Agent44Extra1Finite
import Agent44Extra25Finite
import Agent44Extra25Side
import Agent44Extra31
import Agent44Extra37Growth
import Agent44Extra3Finite
import Agent44Extra3Side
import Agent44Extra45Side
import Agent44Extra48Hole00
import Agent44Extra49Finite
import Agent44Extra4Side
import Agent44Extra51Finite
import Agent44Extra54Packed
import Agent44Extra59Hole00
import Agent44Extra65Side
import Agent44Extra66Hole00
import Agent44Extra67Side
import Agent44Extra6Finite
import Agent44Extra7Side
import Agent44Extra9Packed
import Agent5Extra134Finite
import Agent5Extra6Growth

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent44Raw11LeafCutCrosswalkAfter138

def prior : List PartialMachine :=
  BB6.Agent5Raw11Q0148Q0151ConditionalAfterSix.remBoth

/-- The 50 exact leaf tables registered in agent44-raw11-holdouts. -/
def leafTables : List PartialMachine := [
  BB6.Agent44Extra13Hole00.p,
  BB6.Agent44Extra14Hole00.p,
  BB6.Agent44Extra37Growth.p,
  BB6.Agent44Extra45Side.p,
  BB6.Agent44Extra48Hole00.p,
  BB6.Agent44Extra59Hole00.p,
  BB6.Agent44Extra66Hole00.p,
  BB6.Agent44Extra31.L21.table,
  BB6.Agent44Extra31.L22.table,
  BB6.Agent44Extra31.L23.table,
  BB6.Agent44Extra31.L24.table,
  BB6.Agent44Extra31.L25.table,
  BB6.Agent44Extra31.L26.table,
  BB6.Agent44Extra31.L27.table,
  BB6.Agent44Extra31.L28.table,
  BB6.Agent44Extra1Finite.L3.table,
  BB6.Agent44Extra1Finite.L7.table,
  BB6.Agent44Extra1Finite.L28.table,
  BB6.Agent44Extra6Finite.L0.table,
  BB6.Agent44Extra6Finite.L23.table,
  BB6.Agent44Extra6Finite.L24.table,
  BB6.Agent44Extra6Finite.L46.table,
  BB6.Agent44Extra6Finite.L47.table,
  BB6.Agent44Extra11Finite.L11.table,
  BB6.Agent44Extra11Finite.L12.table,
  BB6.Agent44Extra11Finite.L13.table,
  BB6.Agent44Extra19Finite.L5.table,
  BB6.Agent44Extra25Finite.L5.table,
  BB6.Agent44Extra25Finite.L8.table,
  BB6.Agent44Extra49Finite.L71.table,
  BB6.Agent44Extra49Finite.L76.table,
  BB6.Agent44Extra49Finite.L90.table,
  BB6.Agent44Extra49Finite.L93.table,
  BB6.Agent44Extra51Finite.L50.table,
  BB6.Agent44Extra51Finite.L54.table,
  BB6.Agent44Extra4Side.L6.table,
  BB6.Agent44Extra65Side.L30.table,
  BB6.Agent44Extra67Side.L91.table,
  BB6.Agent44Extra7Side.L20.table,
  BB6.Agent44Extra25Side.L15.table,
  BB6.Agent44Extra3Side.L1.table,
  BB6.Agent44Extra19Side.L6.table,
  BB6.Agent44Extra19Side.L76.table,
  BB6.Agent44Extra54Packed.table,
  BB6.Agent44Extra3Finite.L2.table,
  BB6.Agent44Extra3Finite.L24.table,
  BB6.Agent44Extra9Packed.table,
  BB6.Agent5Extra6Growth.L51.table,
  BB6.Agent5Extra6Growth.L52.table,
  BB6.Agent5Extra134Finite.table
]

def membership : List Bool :=
  leafTables.map (fun p => prior.any (fun q => Q0ExhaustiveTree.sameTable q p))

end BB6.Agent44Raw11LeafCutCrosswalkAfter138

#eval BB6.Agent44Raw11LeafCutCrosswalkAfter138.leafTables.length
#eval BB6.Agent44Raw11LeafCutCrosswalkAfter138.leafTables.map BB6.Agent47PhaseFrontier.tableCode
#eval BB6.Agent44Raw11LeafCutCrosswalkAfter138.membership
