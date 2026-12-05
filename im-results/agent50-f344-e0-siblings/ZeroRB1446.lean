import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50ZeroRB1446
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨false,true,1⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨false,true,4⟩)
  | _,_ => none
abbrev E (r : List Bool) : Z0 := ⟨4,[],r⟩
abbrev P : List Bool := [true,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,false,false]
abbrev X : List Bool := [true,false,true,false,true,false,false,true,false,false,true,false,true]
abbrev S : List Bool := [true,false,true,false,true,false,false,true,false,false,true,false,true,true,false,true,false,true,false,true]
theorem insert (r : List Bool) :
    run0 table 1261 (E (P++r)) = some (E (P++X++r)) := by rfl
def family (n : Nat) : Z0 := E (P++rep X n++S)
theorem first : run0 table 2466 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (n : Nat) :
    run0 table 1261 (family n) = some (family (n+1)) := by
  simpa only [family,rep,List.append_assoc] using insert (rep X n++S)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 2466 (fun _ => 1261) first
    (by intro n; decide) growth m hm
#print axioms insert
#print axioms first
#print axioms growth
#print axioms never
end BB6.Agent50ZeroRB1446
