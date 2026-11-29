import Agent46CounterCheck
import FastFAR
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44Counters
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump.Auto BB6Coverage.Agent31Pump.Auto.Counter
namespace B0RBLeaf5
-- 1RB1RF_1RC0RB_0RD0LE_1LD1LB_0LA1LA_---0LC
def table : PartialMachine := fromCodes [7, 23, 11, 5, 13, 16, 14, 6, 0, 2, 24, 8]
def shape : Shape := ⟨0, [false], [false, false, false, false, false, false], [false, false], [true, true], [true, true], [false]⟩
def cert : Counter.Cert := ⟨shape, 46, [],
  ⟨List.replicate 46 Action.step, 0, 46⟩,
  ⟨List.replicate 15 Action.step ++ [.right [false, false] [true, true, true, true, true] [true, true] [true, true] (.lit [false, false]) (.lit [false, false]) 10] ++ List.replicate 31 Action.step ++ [.left [true, true, true, true, true, true, true] [] [true, true] [false, false] (.lit [false, false]) (.lit [true, true]) 4] ++ List.replicate 14 Action.step, 14, 60⟩,
  ⟨List.replicate 60 Action.step, 0, 60⟩,
  ⟨List.replicate 15 Action.step ++ [.right [false, false] [true, true, true, true, true] [true, true] [true, true] (.lit [false, false]) (.lit [true, true]) 10] ++ List.replicate 41 Action.step ++ [.left [true, true, true, true, true, true, true, true, true] [] [true, true] [false, false] (.lit [false, false]) (.lit [true, true]) 4] ++ List.replicate 18 Action.step, 14, 74⟩⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end B0RBLeaf5

end BB6.Agent16Raw44Counters
