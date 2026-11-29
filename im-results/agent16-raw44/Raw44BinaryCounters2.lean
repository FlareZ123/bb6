import Agent46CounterCheck
import FastFAR
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44Counters
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump.Auto BB6Coverage.Agent31Pump.Auto.Counter
namespace B0RDLeaf122
-- 1RB---_1RC0RD_0RD1RE_1LD1LB_1RA0LF_0RE0LF
def table : PartialMachine := fromCodes [7, 24, 11, 13, 13, 19, 14, 6, 3, 20, 17, 20]
def shape : Shape := ⟨0, [false, true, false], [false], [false, false, false, false, false], [false, true, false, false, false], [true], [false]⟩
def cert : Counter.Cert := ⟨shape, 15, [],
  ⟨List.replicate 16 Action.step, 0, 16⟩,
  ⟨[.right [false, true] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 18 Action.step ++ [.left [true, true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false, false]) 5] ++ List.replicate 10 Action.step, 12, 28⟩,
  ⟨List.replicate 24 Action.step, 0, 24⟩,
  ⟨[.right [false, true] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true]) 7] ++ List.replicate 22 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true]) 5] ++ List.replicate 14 Action.step, 12, 36⟩⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end B0RDLeaf122

namespace B1RCLeaf144
-- 1RB---_1RC1RC_0RD1RE_1LD1LB_1RA0LF_0RE0LF
def table : PartialMachine := fromCodes [7, 24, 11, 11, 13, 19, 14, 6, 3, 20, 17, 20]
def shape : Shape := ⟨0, [false, true, false], [false], [false, false, false, false, false], [false, true, false, false, false], [true], [false]⟩
def cert : Counter.Cert := ⟨shape, 13, [],
  ⟨List.replicate 14 Action.step, 0, 14⟩,
  ⟨[.right [false, true] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 16 Action.step ++ [.left [true, true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false, false]) 5] ++ List.replicate 10 Action.step, 12, 26⟩,
  ⟨List.replicate 22 Action.step, 0, 22⟩,
  ⟨[.right [false, true] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true]) 7] ++ List.replicate 20 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true]) 5] ++ List.replicate 14 Action.step, 12, 34⟩⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end B1RCLeaf144

end BB6.Agent16Raw44Counters
