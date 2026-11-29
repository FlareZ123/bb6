import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D12V17Constant.R000
open BB6Coverage BB6Coverage.Agent31Pump
def p : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,false,3⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨false,false,0⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | _,_ => none
def family (k : Nat) : Z0 := ⟨0,[true,true,true,false,true,true,false,true],[false,false]++rep [false,true,false,false,false,true,false,true,false,true] k++[false,true,false,true]⟩
theorem first : run0 p 91 ⟨0,[],[]⟩ = some (family 0) := by rfl
theorem growth (k : Nat) : run0 p 258 (family k) = some (family (k+1)) := by rfl
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 91 (fun _ => 258) first (by intro k; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent49.Box27D12V17Constant.R000
