import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent46Raw13Coupled7OneLBDrift
open BB6Coverage BB6Coverage.Agent31Pump
/-- 1RB1LD1RC0RB1LA1LB0LE0LA0LF---1RF0RD -/
def p : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some {write := true, right := true, next := 1})
  | 0,true => some (some {write := true, right := false, next := 3})
  | 1,false => some (some {write := true, right := true, next := 2})
  | 1,true => some (some {write := false, right := true, next := 1})
  | 2,false => some (some {write := true, right := false, next := 0})
  | 2,true => some (some {write := true, right := false, next := 1})
  | 3,false => some (some {write := false, right := false, next := 4})
  | 3,true => some (some {write := false, right := false, next := 0})
  | 4,false => some (some {write := false, right := false, next := 5})
  | 4,true => none
  | 5,false => some (some {write := true, right := true, next := 5})
  | 5,true => some (some {write := false, right := true, next := 3})
  | _,_ => none
abbrev P : List Bool := true::List.replicate 21 false
abbrev D : List Bool := [true,false,false,false,false]
abbrev S : List Bool := List.replicate 36 false++[true]
def family (n : Nat) : Z0 := ⟨0,P++rep D n++S,[true]⟩

theorem drift (L : List Bool) :
    run0 p 369 ⟨0,P++L,[true]⟩ = some ⟨0,P++D++L,[true]⟩ := by with_unfolding_all rfl

theorem advance (n : Nat) : run0 p 369 (family n) = some (family (n+1)) := by
  simpa only [family,rep,List.append_assoc] using drift (rep D n++S)

theorem seed : run0 p 3387 ⟨0,[],[]⟩ = some (family 0) := by decide

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 3387 (fun _ => 369) seed (fun _ => by decide) advance m hm

#print axioms drift
#print axioms seed
#print axioms never
end BB6.Agent46Raw13Coupled7OneLBDrift
