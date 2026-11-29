import Agent46AutoPump

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent13.Box33D18V2Pump
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
-- Discovered using Agent48's autopump.py, checked by original AutoPump.


namespace M2
-- Exact row codes: 8,24,11,6,1,13,18,19,2,9,4,0
def partialTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some none
  | _,_ => none
def cert : Cert := ⟨23, ⟨5, .periodic [false] [true,true,true,true,true,true] (.lit [true,true,true,true,true,false,false]), .lit []⟩, 1,
  List.replicate 3 Action.step ++ [.left [true,true] [] [true,true,true,true,true,true] [false,true,false,false,true,false] (.lit [true,true,true,true,true,false,false]) (.lit [true]) 6] ++ List.replicate 9 Action.step ++ [.right [false] [true,false,false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] (.lit [false,false,false]) (.lit [true]) 10] ++ List.replicate 14 Action.step ++ [.left [true,true,true,true,true,true,true,true,true] [] [true,true,true,true,true,true] [false,true,false,false,true,false] (.lit [false,false,false]) (.lit [true]) 6] ++ List.replicate 15 Action.step ++ [.right [true] [false,true,false,false,true,false,false,true,false] [false,true,false,false,true,false] [true,true,true,true,true,true] (.lit [false,false]) (.lit [true]) 10] ++ List.replicate 15 Action.step, 32, 56⟩
theorem checked : check partialTable cert = true := by decide +kernel
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m :=
  check_never partialTable cert checked m hm
#print axioms compatible_never
end M2

end BB6.Agent13.Box33D18V2Pump
