import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent44Extra25Finite
namespace L5
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,true,0⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none
def z0 : P := startP
def z1533 : P := ⟨5,4379790634867,0⟩
theorem span0_1533 : runP table 1533 z0 = some z1533 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 1539 m :=
  lastPacked 1539 table 1533 (5,true) z1533 span0_1533 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 1539) table := .leaf _ safe
#print axioms cover
end L5
namespace L8
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,true,0⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | _,_ => none
def z0 : P := startP
def z1519 : P := ⟨5,4379790634869,0⟩
theorem span0_1519 : runP table 1519 z0 = some z1519 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 1525 m :=
  lastPacked 1525 table 1519 (5,true) z1519 span0_1519 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 1525) table := .leaf _ safe
#print axioms cover
end L8
end BB6.Agent44Extra25Finite
