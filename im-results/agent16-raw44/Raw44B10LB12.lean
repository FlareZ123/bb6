import Agent46AutoPump
import FastFAR
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10LB12
open BB6Coverage BB6Coverage.FAR BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
-- 1RB1RE_1RC0LB_0RD0LE_1LD1LB_---0RF_0RE1RA
def table : PartialMachine := fromCodes [7, 19, 11, 4, 13, 16, 14, 6, 24, 21, 17, 3]
def cert : Cert := ⟨35, ⟨0, .periodic [true, true, false, false, false, false] [false] (.lit [true]), .periodic [true, true] [true, true, true] (.lit [])⟩, 1,
  [.right [true, true, false] [true, true] [true, true, true] [true, true, false] (.periodic [false, false, false] [false] (.lit [true])) (.lit []) 3] ++ List.replicate 6 Action.step ++ [.left [false, false, true, true, true, false, true, true, false] [] [true, true, false] [true, true, true] (.periodic [false, false, false] [false] (.lit [true])) (.lit []) 7] ++ List.replicate 23 Action.step, 10, 29⟩
theorem checked : check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := check_never table cert checked m hm
#print axioms never
end BB6.Agent16Raw44B10LB12
