import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent44Extra11Finite
namespace L11
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨false,true,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none
def z0 : P := startP
def z1932 : P := ⟨5,71348387394803576,0⟩
theorem span0_1932 : runP table 1932 z0 = some z1932 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 1938 m :=
  lastPacked 1938 table 1932 (5,false) z1932 span0_1932 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 1938) table := .leaf _ safe
#print axioms cover
end L11
namespace L12
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨false,true,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none
def z0 : P := startP
def z1996 : P := ⟨5,71348387394803578,0⟩
theorem span0_1996 : runP table 1996 z0 = some z1996 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 2002 m :=
  lastPacked 2002 table 1996 (5,false) z1996 span0_1996 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 2002) table := .leaf _ safe
#print axioms cover
end L12
namespace L13
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨false,true,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,true,5⟩)
  | 4,true => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,2⟩)
  | _,_ => none
def z0 : P := startP
def z1868 : P := ⟨5,71348387394803578,0⟩
theorem span0_1868 : runP table 1868 z0 = some z1868 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 1874 m :=
  lastPacked 1874 table 1868 (5,false) z1868 span0_1868 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 1874) table := .leaf _ safe
#print axioms cover
end L13
end BB6.Agent44Extra11Finite
