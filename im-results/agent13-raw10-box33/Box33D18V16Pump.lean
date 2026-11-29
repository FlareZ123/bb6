import Agent46AutoPump

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent13.Box33D18V16Pump
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
-- Discovered using Agent48's autopump.py, checked by original AutoPump.
namespace M0
-- Exact row codes: 8,18,11,7,1,13,18,4,16,22,0,10
def partialTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some none
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def cert : Cert := ⟨1, ⟨1, .lit [false,true], .periodic [] [true,true,true,true,true] (.lit [])⟩, 1,
  List.replicate 3 Action.step ++ [.right [false,false] [true] [true,true,true,true,true] [false,false,true,true,false] (.lit []) (.lit []) 7] ++ List.replicate 3 Action.step ++ [.left [false,true,true,true,false] [] [false,false,true,true,false] [true,true,true,true,true] (.lit []) (.lit []) 11] ++ List.replicate 11 Action.step, 18, 17⟩
theorem checked : check partialTable cert = true := by decide +kernel
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m :=
  check_never partialTable cert checked m hm
#print axioms compatible_never
end M0

namespace M1
-- Exact row codes: 8,20,11,7,1,13,18,4,16,24,0,10
def partialTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some none
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def cert : Cert := ⟨1, ⟨1, .lit [false,true], .periodic [] [true,true,true,true,true] (.lit [])⟩, 1,
  List.replicate 3 Action.step ++ [.right [false,false] [true] [true,true,true,true,true] [true,true,true,true,false] (.lit []) (.lit []) 7] ++ List.replicate 7 Action.step ++ [.left [true,true,true,true,false] [] [true,true,true,true,false] [true,true,true,true,true] (.lit []) (.lit []) 9] ++ List.replicate 7 Action.step, 16, 17⟩
theorem checked : check partialTable cert = true := by decide +kernel
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m :=
  check_never partialTable cert checked m hm
#print axioms compatible_never
end M1

namespace M2
-- Exact row codes: 8,22,11,7,1,13,18,4,16,10,0,18
def partialTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => some none
  | 5,true => some (some ⟨false,true,4⟩)
  | _,_ => none
def cert : Cert := ⟨1, ⟨1, .lit [false,true], .periodic [] [true,true,true,true,true] (.lit [])⟩, 1,
  List.replicate 3 Action.step ++ [.right [false,false] [true] [true,true,true,true,true] [false,false,true,true,false] (.lit []) (.lit []) 7] ++ List.replicate 3 Action.step ++ [.left [false,true,true,true,false] [] [false,false,true,true,false] [true,true,true,true,true] (.lit []) (.lit []) 11] ++ List.replicate 11 Action.step, 18, 17⟩
theorem checked : check partialTable cert = true := by decide +kernel
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m :=
  check_never partialTable cert checked m hm
#print axioms compatible_never
end M2

namespace M3
-- Exact row codes: 8,24,11,7,1,13,18,4,16,10,0,20
def partialTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => some none
  | 5,true => some (some ⟨true,true,4⟩)
  | _,_ => none
def cert : Cert := ⟨1, ⟨1, .lit [false,true], .periodic [] [true,true,true,true,true] (.lit [])⟩, 1,
  List.replicate 3 Action.step ++ [.right [false,false] [true] [true,true,true,true,true] [true,true,true,true,false] (.lit []) (.lit []) 7] ++ List.replicate 7 Action.step ++ [.left [true,true,true,true,false] [] [true,true,true,true,false] [true,true,true,true,true] (.lit []) (.lit []) 9] ++ List.replicate 7 Action.step, 16, 17⟩
theorem checked : check partialTable cert = true := by decide +kernel
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m :=
  check_never partialTable cert checked m hm
#print axioms compatible_never
end M3


namespace M5
-- Exact row codes: 8,11,11,0,1,13,18,22,16,3,23,19
def partialTable : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,2⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some none
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 3,true => some (some ⟨false,true,5⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none
def cert : Cert := ⟨1, ⟨1, .lit [false,true], .periodic [] [true,true,true,true,true] (.lit [])⟩, 1,
  List.replicate 3 Action.step ++ [.right [false] [true] [true,true,true,true,true] [true,true,true,true,true] (.lit [false]) (.lit []) 15] ++ List.replicate 2 Action.step ++ [.left [false,false,true] [] [true,true,true,true,true] [true,true,true,true,true] (.lit [false]) (.lit []) 7] ++ List.replicate 2 Action.step ++ [.right [true,false] [true,true] [true,true,true,true,true] [true,true,true,true,true] (.lit []) (.lit []) 15] ++ List.replicate 9 Action.step ++ [.left [false,false,true,true,true] [] [true,true,true,true,true] [true,true,true,true,true] (.lit []) (.lit []) 7] ++ List.replicate 7 Action.step, 44, 23⟩
theorem checked : check partialTable cert = true := by decide +kernel
theorem compatible_never (m : Machine) (hm : compatible partialTable m) : NeverHalts m :=
  check_never partialTable cert checked m hm
#print axioms compatible_never
end M5

end BB6.Agent13.Box33D18V16Pump
