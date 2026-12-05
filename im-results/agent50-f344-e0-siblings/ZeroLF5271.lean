import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50ZeroLF5271
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨false,true,1⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,false,5⟩)
  | 4,true => some (some ⟨true,false,1⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none
abbrev Q (l : List Bool) : Z0 := ⟨2,l,[]⟩
abbrev P : List Bool := [false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,false,false]
abbrev X : List Bool := [false,false,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,true]
abbrev S : List Bool := [false,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true]
theorem pump (l : List Bool) :
    run0 table 1005 (Q (P++l)) = some (Q (P++X++l)) := by rfl
def home (n : Nat) : Z0 := Q (P++rep X n++S)
theorem first : run0 table 1575 ⟨0,[],[]⟩ = some (home 0) := by decide
theorem growth (n : Nat) : run0 table 1005 (home n) = some (home (n+1)) := by
  simpa only [home,rep,List.append_assoc] using pump (rep X n++S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table home 1575 (fun _ => 1005) first
    (by intro n; decide) growth m hm
#print axioms pump
#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent50ZeroLF5271
