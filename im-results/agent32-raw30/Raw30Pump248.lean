import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Pump248
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
-- Literal table 1RB0LE1RC1LA0RD0LB1LB1RF1LC0LD0RA---
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,5⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | _,_ => none
def cert : Cert := ⟨735, ⟨3, .periodic [false,false,true,true,false,true,false] [true,true,true,true,true,true,true,true,true,true,true,true] (.lit [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]), .lit []⟩, 1, List.replicate 9 Action.step ++ [.left [true,true] [] [true,true,true,true,true,true,true,true,true,true,true,true] [false,true,false,true,false,true,false,true,false,true,false,true] (.lit [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]) (.lit [true,false,false,true,false]) 30] ++ List.replicate 61 Action.step ++ [.right [false] [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] [false,true,false,true,false,true,false,true,false,true,false,true] [true,true,true,true,true,true,true,true,true,true,true,true] (.lit [true]) (.lit [true,false,false,true,false]) 96] ++ List.replicate 207 Action.step ++ [.left [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true,true,true,true] [false,true,false,true,false,true,false,true,false,true,false,true] (.lit [true]) (.lit [true,false,false,true,false]) 30] ++ List.replicate 82 Action.step ++ [.right [false] [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] [false,true,false,true,false,true,false,true,false,true,false,true] [true,true,true,true,true,true,true,true,true,true,true,true] (.lit [true,false,true,false,true]) (.lit [true,false,false,true,false]) 96] ++ List.replicate 224 Action.step ++ [.left [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true,true,true,true,true,true,true] [false,true,false,true,false,true,false,true,false,true,false,true] (.lit [true,false,true,false,true]) (.lit [true,false,false,true,false]) 30] ++ List.replicate 70 Action.step ++ [.right [true,true,false,true,false] [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true] [false,true,false,true,false,true,false,true,false,true,false,true] [true,true,true,true,true,true,true,true,true,true,true,true] (.lit [true]) (.lit [true,false,false,true,false]) 96] ++ List.replicate 267 Action.step, 378, 920⟩
theorem checked : check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  check_never table cert checked m hm
#print axioms never
end BB6.Agent32Raw30Pump248
