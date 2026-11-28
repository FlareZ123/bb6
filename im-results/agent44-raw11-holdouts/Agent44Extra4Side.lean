import CachedPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
namespace BB6.Agent44Extra4Side
namespace L6
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
def witness : Tree := .side 1967 1458 true (-10)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table := .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L6
end BB6.Agent44Extra4Side
