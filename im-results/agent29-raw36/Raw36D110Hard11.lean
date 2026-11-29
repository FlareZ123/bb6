import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29Raw36D110Hard11
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,0⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨true,false,2⟩)
  | _,_ => none

abbrev P : List Bool := [true,false]
abbrev W : List Bool := [true,true,false,true,true]
abbrev T : List Bool := [false,false,true,true,false,false,false,true,true,false,true,true,false,true,true,false]
abbrev R : List Bool := [true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true]
def family (n : Nat) : Z0 := ⟨5,P ++ rep W n ++ T,R⟩

theorem entry : run0 table 900 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem pump (L : List Bool) : run0 table 295 ⟨5,P ++ L,R⟩ = some ⟨5,P ++ W ++ L,R⟩ := by rfl

theorem growth (n : Nat) : run0 table 295 (family n) = some (family (n+1)) := by
  simpa only [family,rep,List.append_assoc] using pump (rep W n ++ T)

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 900 (fun _ => 295) entry (by intro n; decide) growth m hm
#print axioms entry
#print axioms pump
#print axioms never
end BB6.Agent29Raw36D110Hard11
