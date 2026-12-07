import F119SourceBridge
import F119ThirdRoot

namespace F119ThirdSourceBridge
open BusyBeaver

theorem raw_halts_iff_third_classes : IsHalt F119SourceBridge.Source.target ↔
    ∃ k, F119ThirdArithmetic.thirdClasses k ∧ F119.MacroReach F119.start (3^k,1) :=
  F119SourceBridge.raw_halts_iff_local.trans F119ThirdRoot.root_halts_iff_third_classes

#print axioms raw_halts_iff_third_classes
end F119ThirdSourceBridge
