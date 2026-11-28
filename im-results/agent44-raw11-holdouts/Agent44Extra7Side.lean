import CachedPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
namespace BB6.Agent44Extra7Side
namespace L20
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,2⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | _,_ => none
def witness : Tree := .side 2033 1058 false (24)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table := .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L20
end BB6.Agent44Extra7Side
