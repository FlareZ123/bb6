import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent44Extra49Finite
namespace L71
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨false,true,1⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none
def z0 : P := startP
def z2637 : P := ⟨3,201053554793125,0⟩
theorem span0_2637 : runP table 2637 z0 = some z2637 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 2643 m :=
  lastPacked 2643 table 2637 (3,true) z2637 span0_2637 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 2643) table := .leaf _ safe
#print axioms cover
end L71
namespace L76
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,1⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨1,6282923587290,2865855236389⟩
def z5713 : P := ⟨5,14147886163261488856030736117,20⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_5713 : runP table 1617 z4096 = some z5713 := by decide +kernel
theorem span0_5713 : runP table 5713 z0 = some z5713 := joinP span0_4096 span4096_5713
theorem safe : ∀ m, compatible table m → WeightedBound 5719 m :=
  lastPacked 5719 table 5713 (5,true) z5713 span0_5713 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 5719) table := .leaf _ safe
#print axioms cover
end L76
namespace L90
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨1,402107109586650,698782261⟩
def z6743 : P := ⟨5,14147886163261488856030736119,20⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_6743 : runP table 2647 z4096 = some z6743 := by decide +kernel
theorem span0_6743 : runP table 6743 z0 = some z6743 := joinP span0_4096 span4096_6743
theorem safe : ∀ m, compatible table m → WeightedBound 6749 m :=
  lastPacked 6749 table 6743 (5,true) z6743 span0_6743 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 6749) table := .leaf _ safe
#print axioms cover
end L90
namespace L93
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨3,102939420054182764,44783782025⟩
def z4683 : P := ⟨5,14147886163261488856030736119,20⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_4683 : runP table 587 z4096 = some z4683 := by decide +kernel
theorem span0_4683 : runP table 4683 z0 = some z4683 := joinP span0_4096 span4096_4683
theorem safe : ∀ m, compatible table m → WeightedBound 4689 m :=
  lastPacked 4689 table 4683 (5,true) z4683 span0_4683 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 4689) table := .leaf _ safe
#print axioms cover
end L93
end BB6.Agent44Extra49Finite
