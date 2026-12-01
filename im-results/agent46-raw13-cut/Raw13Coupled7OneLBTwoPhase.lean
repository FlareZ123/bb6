import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw13Coupled7OneLBTwoPhase
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto
/-- 1RB1LD1RC0RE1LA1LB0LF0LA0RB0RA1LC--- -/
def p : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some {write := true, right := true, next := 1})
  | 0,true => some (some {write := true, right := false, next := 3})
  | 1,false => some (some {write := true, right := true, next := 2})
  | 1,true => some (some {write := false, right := true, next := 4})
  | 2,false => some (some {write := true, right := false, next := 0})
  | 2,true => some (some {write := true, right := false, next := 1})
  | 3,false => some (some {write := false, right := false, next := 5})
  | 3,true => some (some {write := false, right := false, next := 0})
  | 4,false => some (some {write := false, right := true, next := 1})
  | 4,true => some (some {write := false, right := true, next := 0})
  | 5,false => some (some {write := true, right := false, next := 2})
  | 5,true => none
  | _,_ => none
def c : Cert := {
  entry := 546
  family := ⟨0,(.periodic [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false] [false,false,false,false] (.periodic [true,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false] [true,false,false,true,true,false,false,false] (.lit [true,false,false,true]))),.lit [true]⟩
  increment := 1
  ops := List.replicate 87 Action.step ++
    [.left [] [true,false,true,true,true] [false,false,false,false] [false,true,false,true] (.periodic [true,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false] [true,false,false,true,true,false,false,false] (.lit [true,false,false,true])) (.lit [false,true,false,true,false,true,false,true,false,true,false,true,false,true]) 22] ++
    List.replicate 25 Action.step ++
    [.right [true] [] [false,true,false,true] [false,false,false,false] (.periodic [true,false,false,true,true,false,false,true,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false] [true,false,false,true,true,false,false,false] (.lit [true,false,false,true])) (.lit [false,true,false,true,false,true,false,true,false,true,false,true,false,true]) 4] ++
    List.replicate 125 Action.step ++
    [.left [] [true,true,true,false,true] [false,false,false,false] [false,true,false,true] (.periodic [true,false,false,true,true,false,false,true,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false] [true,false,false,true,true,false,false,false] (.lit [true,false,false,true])) (.lit [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) 22] ++
    List.replicate 35 Action.step ++
    [.right [true] [] [false,true,false,true] [false,false,false,false] (.periodic [true,false,false,false,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false] [true,false,false,true,true,false,false,false] (.lit [true,false,false,true])) (.lit [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]) 4] ++
    List.replicate 20 Action.step
  a := 52
  b := 292
}
theorem checked : check p c = true := by decide

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := check_never p c checked m hm
#print axioms never
end BB6.Agent46Raw13Coupled7OneLBTwoPhase
