import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50OneRAPair
open BB6Coverage BB6Coverage.Agent31Pump
def table (v : Bool) : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => if v then none else some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,true,2⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨true,false,if v then 5 else 1⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => if v then some (some ⟨false,false,1⟩) else none
  | _,_ => none
abbrev P : List Bool := [false,false,true,false,false,true,true,false,false,true,true,false,true,false,true,false,true,false,false,true,false]
abbrev B : List Bool := [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true]
abbrev T : List Bool := [true,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,true]
def home (n : Nat) : Z0 := ⟨3,P++rep B n++T,[]⟩
theorem first (v : Bool) : run0 (table v) 1053 ⟨0,[],[]⟩ = some (home 0) := by cases v <;> decide
theorem pump (v : Bool) (l : List Bool) :
    run0 (table v) 427 ⟨3,P++l,[]⟩ = some ⟨3,P++B++l,[]⟩ := by cases v <;> rfl
theorem growth (v : Bool) (n : Nat) : run0 (table v) 427 (home n) = some (home (n+1)) := by
  simpa only [home,rep,List.append_assoc] using pump v (rep B n++T)
theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) home 1053 (fun _ => 427) (first v) (by intro; decide) (growth v) m hm
#print axioms never
end BB6.Agent50OneRAPair
