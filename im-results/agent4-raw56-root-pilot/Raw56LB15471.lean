import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LB15471
open BB6Coverage BB6Coverage.Agent31Pump

def p : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

open Lean
macro "w" s:str : term => do
  let bs ← s.getString.toList.mapM fun c => if c == '1' then `(true) else if c == '0' then `(false) else Macro.throwError "expected binary word"
  let bs := bs.toArray
  `([$bs,*])

def frame : List Bool := w "111000000000000011100000"
def block : List Bool := w "1110000111"
def tail : List Bool := w "1110000111000000111"

def cfg (n : Nat) : Z0 := ⟨4,w "1",frame ++ (rep block n ++ tail)⟩

theorem pump (R : List Bool) : run0 p 614 ⟨4,w "1",frame ++ R⟩ =
    some ⟨4,w "1",frame ++ (block ++ R)⟩ := by rfl

theorem entry : run0 p 1238 ⟨0,[],[]⟩ = some (cfg 0) := by decide

theorem growth (n : Nat) : run0 p 614 (cfg n) = some (cfg (n+1)) := by
  simpa only [cfg,rep,List.append_assoc] using pump (rep block n ++ tail)

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p cfg 1238 (fun _ => 614) entry (by intro; decide) growth m hm

#print axioms pump
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent11Raw56.LB15471
