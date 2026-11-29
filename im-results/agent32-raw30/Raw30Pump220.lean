import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Pump220
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
-- Literal table 1RB0LA1RC1LA0RD0LB1LB1RE0RF---1LD1RB
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none
def cert : Cert := ⟨890, ⟨0, .lit [], .periodic [false,false,false,false,false,false,true,false,true,false,false,true] [false,true,false,false,true] (.periodic [false,true,false,false,true,false,false,false,false,false,false,false] [true,false,false,true,true,true,false] (.lit [true,false,false,true,true,true,false,false,false,false,true,true,true]))⟩, 1, List.replicate 46 Action.step ++ [.right [false] [false,true,false,true,false,false,true,false,true,false,false,true] [false,true,false,false,true] [true,false,true,false,true] (.lit [true,true,true]) (.periodic [false,true,false,false,true,false,false,false,false,false,false,false] [true,false,false,true,true,true,false] (.lit [true,false,false,true,true,true,false,false,false,false,true,true,true])) 5] ++ List.replicate 24 Action.step ++ [.left [true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true] [] [true,false,true,false,true] [false,true,false,true,false] (.lit [true,true,true]) (.periodic [true,true,true,false,false,false,false,false] [true,false,false,true,true,true,false] (.lit [true,false,false,true,true,true,false,false,false,false,true,true,true])) 21] ++ List.replicate 114 Action.step ++ [.right [false] [false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false] [false,true,false,true,false] [true,false,true,false,true] (.lit [true,true,true]) (.periodic [true,true,true,false,false,false,false,false] [true,false,false,true,true,true,false] (.lit [true,false,false,true,true,true,false,false,false,false,true,true,true])) 5] ++ List.replicate 41 Action.step ++ [.left [true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true] [] [true,false,true,false,true] [true,false,true,false,false] (.lit [true,true,true]) (.periodic [false,true,true,true,true,true,false,false,false,false,false] [true,false,false,true,true,true,false] (.lit [true,false,false,true,true,true,false,false,false,false,true,true,true])) 21] ++ List.replicate 115 Action.step ++ [.right [false] [false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false] [true,false,true,false,false] [true,false,true,false,true] (.lit [true,true,true]) (.periodic [false,true,true,true,true,true,false,false,false,false,false] [true,false,false,true,true,true,false] (.lit [true,false,false,true,true,true,false,false,false,false,true,true,true])) 5] ++ List.replicate 97 Action.step ++ [.left [true,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true] [] [true,false,true,false,true] [true,false,false,true,false] (.lit [true,true,true]) (.periodic [false,false,false,false,false,false,true,false,false,true,true,true,false] [true,false,false,true,true,true,false] (.lit [true,false,false,true,true,true,false,false,false,false,true,true,true])) 21] ++ List.replicate 79 Action.step, 78, 516⟩
theorem checked : check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  check_never table cert checked m hm
#print axioms never
end BB6.Agent32Raw30Pump220
