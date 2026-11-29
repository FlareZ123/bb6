import Raw44TernaryCounter
import FastFAR
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44TernaryCerts
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump.Auto BB6.Agent16Raw44Ternary
namespace B0RDLeaf133
-- 1RB---_1RC0RD_0RD1RE_1LD1LB_1RA1LF_0RA0LF
def table : PartialMachine := fromCodes [7, 24, 11, 13, 13, 19, 14, 6, 3, 22, 1, 20]
def shape : Shape := ⟨0, [false, false], [false], [false, false, false, false, false], [true, true, false, false, false], [false, true, false, false, false], [true, true], [false, true], false⟩
def cert : BB6.Agent16Raw44Ternary.Cert := ⟨shape, 14, [], false,
  ⟨List.replicate 14 Action.step, 0, 14⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 18 Action.step ++ [.left [true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true, false, false, false]) 5] ++ List.replicate 8 Action.step, 12, 26⟩,
  ⟨List.replicate 8 Action.step, 0, 8⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true, false, false, false]) 7] ++ List.replicate 11 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false, false]) 5] ++ List.replicate 9 Action.step, 12, 20⟩,
  ⟨List.replicate 8 Action.step, 0, 8⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true]) 7] ++ List.replicate 11 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true]) 5] ++ List.replicate 9 Action.step, 12, 20⟩,
  ⟨List.replicate 26 Action.step, 0, 26⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, true]) 7] ++ List.replicate 25 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true]) 5] ++ List.replicate 13 Action.step, 12, 38⟩⟩
theorem checked : BB6.Agent16Raw44Ternary.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent16Raw44Ternary.never table cert checked m hm
#print axioms never
end B0RDLeaf133

namespace B0RDLeaf134
-- 1RB---_1RC0RD_0RD1RE_1LD1LB_1RA1LF_0RE0LF
def table : PartialMachine := fromCodes [7, 24, 11, 13, 13, 19, 14, 6, 3, 22, 17, 20]
def shape : Shape := ⟨0, [false, true, false], [], [false, false, false, false, false], [false, true, true, false, false], [false, false, true, false, false], [true, true], [true, true], true⟩
def cert : BB6.Agent16Raw44Ternary.Cert := ⟨shape, 15, [], false,
  ⟨List.replicate 16 Action.step, 0, 16⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 18 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true, false, false]) 5] ++ List.replicate 10 Action.step, 12, 28⟩,
  ⟨List.replicate 10 Action.step, 0, 10⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, true, true, false, false]) 7] ++ List.replicate 11 Action.step ++ [.left [true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false]) 5] ++ List.replicate 11 Action.step, 12, 22⟩,
  ⟨List.replicate 26 Action.step, 0, 26⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true]) 7] ++ List.replicate 24 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true]) 5] ++ List.replicate 14 Action.step, 12, 38⟩,
  ⟨List.replicate 26 Action.step, 0, 26⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true]) 7] ++ List.replicate 24 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true]) 5] ++ List.replicate 14 Action.step, 12, 38⟩⟩
theorem checked : BB6.Agent16Raw44Ternary.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent16Raw44Ternary.never table cert checked m hm
#print axioms never
end B0RDLeaf134

namespace B1RCLeaf168
-- 1RB---_1RC1RC_0RD1RE_1LD1LB_1RA1LF_0RA0LF
def table : PartialMachine := fromCodes [7, 24, 11, 11, 13, 19, 14, 6, 3, 22, 1, 20]
def shape : Shape := ⟨0, [false, false], [false], [false, false, false, false, false], [true, true, false, false, false], [false, true, false, false, false], [true, true], [false, true], false⟩
def cert : BB6.Agent16Raw44Ternary.Cert := ⟨shape, 12, [], false,
  ⟨List.replicate 12 Action.step, 0, 12⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 16 Action.step ++ [.left [true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true, false, false, false]) 5] ++ List.replicate 8 Action.step, 12, 24⟩,
  ⟨List.replicate 8 Action.step, 0, 8⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true, false, false, false]) 7] ++ List.replicate 11 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false, false]) 5] ++ List.replicate 9 Action.step, 12, 20⟩,
  ⟨List.replicate 8 Action.step, 0, 8⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true]) 7] ++ List.replicate 11 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true]) 5] ++ List.replicate 9 Action.step, 12, 20⟩,
  ⟨List.replicate 24 Action.step, 0, 24⟩,
  ⟨[.right [false] [false, false, true, false, false, false] [false, true, false, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, true]) 7] ++ List.replicate 23 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true]) 5] ++ List.replicate 13 Action.step, 12, 36⟩⟩
theorem checked : BB6.Agent16Raw44Ternary.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent16Raw44Ternary.never table cert checked m hm
#print axioms never
end B1RCLeaf168

namespace B1RCLeaf169
-- 1RB---_1RC1RC_0RD1RE_1LD1LB_1RA1LF_0RE0LF
def table : PartialMachine := fromCodes [7, 24, 11, 11, 13, 19, 14, 6, 3, 22, 17, 20]
def shape : Shape := ⟨0, [false, true, false], [], [false, false, false, false, false], [false, true, true, false, false], [false, false, true, false, false], [true, true], [true, true], true⟩
def cert : BB6.Agent16Raw44Ternary.Cert := ⟨shape, 13, [], false,
  ⟨List.replicate 14 Action.step, 0, 14⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, false, false, false, false]) 7] ++ List.replicate 16 Action.step ++ [.left [true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true, false, false]) 5] ++ List.replicate 10 Action.step, 12, 26⟩,
  ⟨List.replicate 10 Action.step, 0, 10⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [false, true, true, false, false]) 7] ++ List.replicate 11 Action.step ++ [.left [true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, false, false]) 5] ++ List.replicate 11 Action.step, 12, 22⟩,
  ⟨List.replicate 22 Action.step, 0, 22⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true]) 7] ++ List.replicate 20 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true]) 5] ++ List.replicate 14 Action.step, 12, 34⟩,
  ⟨List.replicate 22 Action.step, 0, 22⟩,
  ⟨[.right [false, true] [false, false, true, false, false] [false, false, true, false, false] [true, true, true, true, true] (.lit [false]) (.lit [true, true]) 7] ++ List.replicate 20 Action.step ++ [.left [true, true, true, true, true, true, true, true, true, true, true, true] [] [true, true, true, true, true] [false, false, false, false, false] (.lit [false]) (.lit [true, true]) 5] ++ List.replicate 14 Action.step, 12, 34⟩⟩
theorem checked : BB6.Agent16Raw44Ternary.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent16Raw44Ternary.never table cert checked m hm
#print axioms never
end B1RCLeaf169

end BB6.Agent16Raw44TernaryCerts
