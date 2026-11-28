import CachedPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent44Extra31
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
namespace L21
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none
def witness : Tree := .side 2277 3 false (-15)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L21
namespace L22
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
def witness : Tree := .side 2217 3 false (-15)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L22
namespace L23
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none
def witness : Tree := .side 2257 3 false (-15)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L23
namespace L24
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none
def witness : Tree := .side 4319 3 false (-15)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L24
namespace L25
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def witness : Tree := .side 3309 3 false (-13)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L25
namespace L26
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none
def witness : Tree := .side 2237 3 false (-15)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L26
namespace L27
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,true,4⟩)
  | _,_ => none
def witness : Tree := .side 4105 3 false (-15)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L27
namespace L28
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none
def witness : Tree := .side 2647 3 false (-15)
theorem checked : BB6.Agent5CachedPhaseTree.rootCheck 0 table witness = true := by decide +kernel
theorem cover (B : Nat) : Cover (WeightedBound B) table :=
  .leaf _ (BB6.Agent5CachedPhaseTree.sound B table witness (by decide) checked)
#print axioms cover
end L28
end BB6.Agent44Extra31
