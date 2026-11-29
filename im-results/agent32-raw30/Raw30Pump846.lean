/- REPAIR CANDIDATE 2026-11-29: the second and third `.right` actions each had an `rp` prefix truncated by the same suffix `[true,false,false]`. The focused diagnostic [46245865999](https://github.com/FlareZ123/bb6/actions/runs/46245865999) confirms that appending the suffix at both actions yields `traceRun = some`, preserves `a=534`, `b=1236`, passes `z_ok`, and makes the subsequent left-sweep conditions `c1=c2=c3=true`. This production source includes those two suffixes; full ZeroLE child acceptance remains pending. -/
import Agent46AutoPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30Pump846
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
def cert : Cert := ⟨857, ⟨0, .lit [], .periodic [false,false,false] [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false] (.lit [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false])⟩, 1, List.replicate 10 Action.step ++ [.right [false] [true,false,false] [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false] [true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false]) 39] ++ List.replicate 79 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] [] [true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 290 Action.step ++ [.right [false] [true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 39] ++ List.replicate 85 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [] [true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 285 Action.step ++ [.right [false] [false,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] (.lit [true]) (.lit [false]) 39] ++ List.replicate 92 Action.step ++ [.left [true,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] [] [true,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true] [false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false] (.lit [true]) (.lit [false]) 139] ++ List.replicate 395 Action.step, 534, 1236⟩
theorem checked : check table cert = true := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  check_never table cert checked m hm
#print axioms never
end BB6.Agent32Raw30Pump846
