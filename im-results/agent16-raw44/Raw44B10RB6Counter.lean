import Agent46CounterCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RB6
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto BB6Coverage.Agent31Pump.Auto.Counter

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

def shape : Shape := ⟨0,[false],[false,false,false,false,false,false],[false,false],[true,true],[],[true]⟩

def stop0 : Macro := ⟨List.replicate 46 Action.step, 0, 46⟩
def stopS : Macro := ⟨List.replicate 15 Action.step ++ [.right [false,false] [true,true,true,true,true] [true,true] [true,true] (.lit [false,false]) (.lit [false,false]) 10] ++ List.replicate 31 Action.step ++ [.left [true,true,true,true,true,true,true] [] [true,true] [false,false] (.lit [false,false]) (.lit [true,true]) 4] ++ List.replicate 14 Action.step, 14, 60⟩
def over0 : Macro := ⟨List.replicate 46 Action.step, 0, 46⟩
def overS : Macro := ⟨List.replicate 15 Action.step ++ [.right [false,false] [true,true,true,true,true] [true,true] [true,true] (.lit [false,false]) (.lit []) 10] ++ List.replicate 31 Action.step ++ [.left [true,true,true,true,true,true,true] [] [true,true] [false,false] (.lit [false,false]) (.lit [true,true]) 4] ++ List.replicate 14 Action.step, 14, 60⟩

def cert : Counter.Cert := ⟨shape,46,[true],stop0,stopS,over0,overS⟩
theorem checked : Counter.check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Counter.never table cert checked m hm
#print axioms never
end BB6.Agent16Raw44B10RB6
