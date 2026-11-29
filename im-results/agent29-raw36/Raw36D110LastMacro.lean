import SweepPumping
set_option maxRecDepth 100000
namespace BB6.Agent29Raw36D110LastMacro
open BB6Coverage BB6Coverage.Agent31Pump
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,0⟩)
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none
def B (L R : List Bool) : Z0 := ⟨1,R.headD false::L,R.tail⟩
def F (L R : List Bool) : Z0 := ⟨5,L,R⟩
theorem entry : run0 table 1 ⟨0,[],[]⟩ = some (B [true] []) := by rfl
theorem b1 (L R : List Bool) : run0 table 1 (B L (true::R)) = some (B (false::L) R) := by rfl
theorem b010 (L R : List Bool) : run0 table 3 (B L ([false,true,false]++R)) = some (B ([true,false,true]++L) R) := by rfl
theorem b011 (L R : List Bool) : run0 table 3 (B L ([false,true,true]++R)) = some (F ([false,true]++L) (false::R)) := by rfl
theorem b000 (L R : List Bool) : run0 table 6 (B L ([false,false,false]++R)) = some (F ([false,true,false]++L) R) := by rfl
theorem b00100 (L R : List Bool) : run0 table 4 (B L ([false,false,true,false,false]++R)) = some (F ([false,true,false,false,true]++L) R) := by rfl
theorem b00101 (L R : List Bool) : run0 table 4 (B L ([false,false,true,false,true]++R)) = some (F ([true,true,false,false,true]++L) R) := by rfl
theorem b0011 (L R : List Bool) : run0 table 4 (B L ([false,false,true,true]++R)) = none := by rfl
theorem f1 (L R : List Bool) : run0 table 1 (F (true::L) R) = some (F L (false::R)) := by rfl
theorem f01 (L R : List Bool) : run0 table 2 (F ([false,true]++L) R) = some (F L ([false,true]++R)) := by rfl
theorem f00 (L R : List Bool) : run0 table 3 (F ([false,false]++L) R) = some (B ([false,true]++L) R) := by rfl
#print axioms b0011
end BB6.Agent29Raw36D110LastMacro
