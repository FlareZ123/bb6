import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50OneLF27883
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨false,true,0⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨false,false,4⟩)
  | _,_ => none
abbrev P : List Bool := [false,false,false,false,false,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,false]
abbrev B : List Bool := [true,false,true,true,false,true,false,true,false]
abbrev T : List Bool := [true,false,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,false,true]
def home (n : Nat) : Z0 := ⟨5,P++rep B n++T,[]⟩
theorem first : run0 table 1768 ⟨0,[],[]⟩ = some (home 0) := by decide
theorem pump (l : List Bool) :
    run0 table 283 ⟨5,P++l,[]⟩ = some ⟨5,P++B++l,[]⟩ := by rfl
theorem growth (n : Nat) : run0 table 283 (home n) = some (home (n+1)) := by
  simpa only [home,rep,List.append_assoc] using pump (rep B n++T)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table home 1768 (fun _ => 283) first (by intro; decide) growth m hm
#print axioms never
end BB6.Agent50OneLF27883
