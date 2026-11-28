import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent44Extra1Finite
namespace L3
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨false,true,1⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨1,12009498790368594,46003439960210476810902084885⟩
def z4227 : P := ⟨5,1398089,395166540265207078358781661818884017460⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_4227 : runP table 131 z4096 = some z4227 := by decide +kernel
theorem span0_4227 : runP table 4227 z0 = some z4227 := joinP span0_4096 span4096_4227
theorem safe : ∀ m, compatible table m → WeightedBound 4233 m :=
  lastPacked 4233 table 4227 (5,true) z4227 span0_4227 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 4233) table := .leaf _ safe
#print axioms cover
end L3
namespace L7
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨false,true,1⟩)
  | 3,true => some (some ⟨false,false,4⟩)
  | 4,false => some (some ⟨true,false,3⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨4,10,12948817191410305543660557498773675462398634⟩
def z4387 : P := ⟨5,1398089,395166540265207078358781661818884017460⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_4387 : runP table 291 z4096 = some z4387 := by decide +kernel
theorem span0_4387 : runP table 4387 z0 = some z4387 := joinP span0_4096 span4096_4387
theorem safe : ∀ m, compatible table m → WeightedBound 4393 m :=
  lastPacked 4393 table 4387 (5,true) z4387 span0_4387 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 4393) table := .leaf _ safe
#print axioms cover
end L7
namespace L28
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,4⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,false => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none
def z0 : P := startP
def z1757 : P := ⟨3,4,4294967295⟩
theorem span0_1757 : runP table 1757 z0 = some z1757 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 1763 m :=
  lastPacked 1763 table 1757 (3,false) z1757 span0_1757 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 1763) table := .leaf _ safe
#print axioms cover
end L28
end BB6.Agent44Extra1Finite
