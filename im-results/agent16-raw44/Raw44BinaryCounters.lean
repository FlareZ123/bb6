import Agent46CounterCheck
import FastFAR
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44Counters
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump.Auto BB6Coverage.Agent31Pump.Auto.Counter
namespace B0RDLeaf76
-- 1RB0LE_1RC0RD_0RD1RA_1LD1LB_0RA0LF_---0LE
def table : PartialMachine := fromCodes [7, 16, 11, 13, 13, 3, 14, 6, 1, 20, 24, 16]
def shape : Shape := ⟨0, [false, false], [false, false], [false, false, false, false], [true, false, false, false], [true], [false]⟩
def cert : Counter.Cert := ⟨shape, 14, [],
  ⟨List.replicate 14 Action.step, 0, 14⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [true, false, false, false] [true, true, true, true] (.lit [false]) (.lit [false, false, false, false]) 6] ++ List.replicate 17 Action.step ++ [.left [true, true, true, true, true, true] [false] [true, true, true, true] [false, false, false, false] (.lit [false]) (.lit [true, false, false, false]) 4] ++ List.replicate 7 Action.step, 10, 24⟩,
  ⟨List.replicate 24 Action.step, 0, 24⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [true, false, false, false] [true, true, true, true] (.lit [false]) (.lit [true]) 6] ++ List.replicate 23 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true] [false] [true, true, true, true] [false, false, false, false] (.lit [false]) (.lit [true]) 4] ++ List.replicate 11 Action.step, 10, 34⟩⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end B0RDLeaf76

namespace B0RDLeaf107
-- 1RB1RE_1RC0RD_0RD1RA_1LD1LB_---1LF_0RA0LF
def table : PartialMachine := fromCodes [7, 19, 11, 13, 13, 3, 14, 6, 24, 22, 1, 20]
def shape : Shape := ⟨0, [false, false], [false, false], [false, false, false, false], [true, false, false, false], [true], [false]⟩
def cert : Counter.Cert := ⟨shape, 16, [],
  ⟨List.replicate 16 Action.step, 0, 16⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [true, false, false, false] [true, true, true, true] (.lit [false]) (.lit [false, false, false, false]) 6] ++ List.replicate 18 Action.step ++ [.left [true, true, true, true, true, true, true] [] [true, true, true, true] [false, false, false, false] (.lit [false]) (.lit [true, false, false, false]) 4] ++ List.replicate 8 Action.step, 10, 26⟩,
  ⟨List.replicate 26 Action.step, 0, 26⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [true, false, false, false] [true, true, true, true] (.lit [false]) (.lit [true]) 6] ++ List.replicate 24 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true] [] [true, true, true, true] [false, false, false, false] (.lit [false]) (.lit [true]) 4] ++ List.replicate 12 Action.step, 10, 36⟩⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end B0RDLeaf107

namespace B0RDLeaf121
-- 1RB---_1RC0RD_0RD1RE_1LD1LB_1RA0LF_0RA0LF
def table : PartialMachine := fromCodes [7, 24, 11, 13, 13, 19, 14, 6, 3, 20, 1, 20]
def shape : Shape := ⟨0, [false, false], [false, false], [false, false, false, false, false], [true, false, false, false, false], [true], [false]⟩
def cert : Counter.Cert := ⟨shape, 14, [],
  ⟨List.replicate 14 Action.step, 0, 14⟩,
  ⟨[.right [false] [false, false, true, false, false, false, false] [true, false, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 18 Action.step ++ [.left [true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false, false, false]) 5] ++ List.replicate 8 Action.step, 12, 26⟩,
  ⟨List.replicate 26 Action.step, 0, 26⟩,
  ⟨[.right [false] [false, false, true, false, false, false, false] [true, false, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true]) 7] ++ List.replicate 25 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true]) 5] ++ List.replicate 13 Action.step, 12, 38⟩⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end B0RDLeaf121

namespace B1RCLeaf143
-- 1RB---_1RC1RC_0RD1RE_1LD1LB_1RA0LF_0RA0LF
def table : PartialMachine := fromCodes [7, 24, 11, 11, 13, 19, 14, 6, 3, 20, 1, 20]
def shape : Shape := ⟨0, [false, false], [false, false], [false, false, false, false, false], [true, false, false, false, false], [true], [false]⟩
def cert : Counter.Cert := ⟨shape, 12, [],
  ⟨List.replicate 12 Action.step, 0, 12⟩,
  ⟨[.right [false] [false, false, true, false, false, false, false] [true, false, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 16 Action.step ++ [.left [true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false, false, false]) 5] ++ List.replicate 8 Action.step, 12, 24⟩,
  ⟨List.replicate 24 Action.step, 0, 24⟩,
  ⟨[.right [false] [false, false, true, false, false, false, false] [true, false, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true]) 7] ++ List.replicate 23 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [false] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true]) 5] ++ List.replicate 13 Action.step, 12, 36⟩⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end B1RCLeaf143

end BB6.Agent16Raw44Counters
