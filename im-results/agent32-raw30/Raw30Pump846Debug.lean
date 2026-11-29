import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Pump846Debug
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
-- Literal table 1RB---1RC0LE0RD0LB1LB0RB0LA1LF1LD0LB
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,1⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,1⟩)
  | 4,false => some (some ⟨false,false,0⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none
def cert : Cert := ⟨857, ⟨0, .lit [], .periodic [false,false,false] [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false] (.lit [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false])⟩, 1, List.replicate 10 Action.step ++ [.right [false] [true,false,false] [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false]) 39] ++ List.replicate 79 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] [] [true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 290 Action.step ++ [.right [false] [true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 39] ++ List.replicate 85 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [] [true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 285 Action.step ++ [.right [false] [false,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] (.lit [true]) (.lit [false]) 39] ++ List.replicate 92 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] [] [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 395 Action.step, 534, 1236⟩

def actionName : Action → String
  | .step => "step"
  | .right _ _ _ _ _ _ _ => "right"
  | .left _ _ _ _ _ _ _ => "left"

def firstBadAction : Nat → List Action → PZ → Option (Nat × String)
  | _, [], _ => none
  | i, op :: ops, z =>
      match action table op z with
      | none => some (i, actionName op)
      | some out => firstBadAction (i+1) ops out.z

def traceSummary : String :=
  match traceRun table cert.ops cert.family with
  | none => "traceRun = none"
  | some out =>
      "traceRun = some; a_ok=" ++ toString (out.a = cert.a) ++
      "; b_ok=" ++ toString (out.b = cert.b) ++
      "; z_ok=" ++ toString (out.z.norm = (cert.family.grow cert.increment).norm)

#eval cert.entry
#eval (0 < cert.b)
#eval decide (run0 table cert.entry ⟨0,[],[]⟩ = some (cert.family.eval 0))
#eval firstBadAction 0 cert.ops cert.family
#eval traceSummary
#eval check table cert

end BB6.Agent32Raw30Pump846Debug
