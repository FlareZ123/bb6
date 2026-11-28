import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent44Extra19Finite
namespace L5
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨true,false,0⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none
def z0 : P := startP
def z1981 : P := ⟨5,34770444056376,0⟩
theorem span0_1981 : runP table 1981 z0 = some z1981 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 1987 m :=
  lastPacked 1987 table 1981 (5,false) z1981 span0_1981 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 1987) table := .leaf _ safe
#print axioms cover
end L5
end BB6.Agent44Extra19Finite
