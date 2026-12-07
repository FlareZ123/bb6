import SweepPumping
namespace BB6.Agent32Raw30OneREOneLFR31
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table : PartialMachine := fun (q,b) => match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none
def left : List Bool := [true,false,true,true,true]
def preWord : List Bool := [false,false,false,false,false,true,true,false,false,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,false,false,false,false]
def suffix : List Bool := [true,true,false,false,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,false,false,true,true,false,false,false,true,true]
def word (k : Nat) := preWord ++ List.replicate (4*k) true ++ suffix
def family (k : Nat) : Z0 := ⟨1,left,word k⟩
theorem arbitraryTail (u : List Bool) : run0 table 948 ⟨1,left,preWord++u⟩ = some ⟨1,left,preWord++[true,true,true,true]++u⟩ := by rfl
theorem growth (k : Nat) : run0 table 948 (family k) = some (family (k+1)) := by
  have h := arbitraryTail (List.replicate (4*k) true ++ suffix)
  have he : [true,true,true,true] ++ List.replicate (4*k) true = List.replicate (4*(k+1)) true := by
    change List.replicate 4 true ++ List.replicate (4*k) true = _
    rw [List.replicate_append_replicate,Nat.mul_succ,Nat.add_comm]
  simpa only [family,word,List.append_assoc,← List.append_assoc [true,true,true,true],he] using h
theorem entry : run0 table 4166 ⟨0,[],[]⟩ = some (family 0) := by decide +kernel
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 4166 (fun _ => 948) entry (by intro k; decide) growth m hm
#print axioms arbitraryTail
#print axioms growth
#print axioms entry
#print axioms never
end BB6.Agent32Raw30OneREOneLFR31
