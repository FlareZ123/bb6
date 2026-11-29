import Raw133RunBlockGeneral

namespace BB6.Agent17E0RE1RF
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent17RunBlock BB6.Agent17RunBlockGeneral

/-- 1RB0LA1RC---0RD1LF1LE0RA0RE1RF1LC0LA. B1 remains unassigned. -/
def machine : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,0⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def rewrite1RF (l : List Nat) (r : List Block) : Option (List Nat × List Block) := do
  let m := l.headD 0
  let lt := l.tail
  match r with
  | [] => some (lt,[(m+1,4)])
  | (z,a)::xs =>
    if z == 1 then some (lt,(m+2,a)::xs)
    else if z == 2 then
      some (0::(m+a)::lt,match xs with | [] => [] | (w,b)::ys => (w+1,b)::ys)
    else if z == 3 then
      match xs with
      | [] => some (0::0::(m+a+2)::lt,[])
      | (w,b)::ys => if w >= 2 then some (0::0::(m+a+2)::lt,(w-1,b)::ys) else none
    else if z == 4 then some (lt,(m+1,a+4)::xs)
    else some (lt,(m+1,4)::(z-4,a)::xs)

/-- Look ahead two blocks precisely for a gap of length two or three.
    The soundness theorem also works if this heuristic is inaccurate. -/
def lookahead (g : Graph Block) (i : Nat) : Nat :=
  match (g.edges i).head? with
  | some ((z,_),_) => if z == 2 || z == 3 then 2 else 1
  | none => 1

def spec : Spec := ⟨machine,rewrite1RF,55,1,lookahead⟩

end BB6.Agent17E0RE1RF
