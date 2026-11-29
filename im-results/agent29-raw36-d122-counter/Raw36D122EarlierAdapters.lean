import Raw36D122VariableCounter
import Raw36D122EFrameCounters

open BB6Coverage
namespace BB6.Agent29D122EarlierAdapters
namespace Variable
def table : PartialMachine := BB6.Agent29D122VariableCounter.p
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent29D122VariableCounter.never m h
end Variable

namespace BRA
def table : PartialMachine := BB6.Agent29D122EFrameCounters.p .bra
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent29D122EFrameCounters.never2 false m h
end BRA

namespace BRB
def table : PartialMachine := BB6.Agent29D122EFrameCounters.p .brb
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent29D122EFrameCounters.never2 true m h
end BRB

namespace ALD
def table : PartialMachine := BB6.Agent29D122EFrameCounters.p .ald
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent29D122EFrameCounters.never4 false m h
end ALD

namespace ALE
def table : PartialMachine := BB6.Agent29D122EFrameCounters.p .ale
theorem never (m : Machine) (h : compatible table m) : NeverHalts m :=
  BB6.Agent29D122EFrameCounters.never4 true m h
end ALE
end BB6.Agent29D122EarlierAdapters

#print axioms BB6.Agent29D122EarlierAdapters.Variable.never
#print axioms BB6.Agent29D122EarlierAdapters.BRA.never
#print axioms BB6.Agent29D122EarlierAdapters.BRB.never
#print axioms BB6.Agent29D122EarlierAdapters.ALD.never
#print axioms BB6.Agent29D122EarlierAdapters.ALE.never
