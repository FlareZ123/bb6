import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent44Extra51Finite
namespace L50
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,3⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨1,127826407,58167561757251502949652⟩
def z4282 : P := ⟨3,154532644599250822277693343131551,0⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_4282 : runP table 186 z4096 = some z4282 := by decide +kernel
theorem span0_4282 : runP table 4282 z0 = some z4282 := joinP span0_4096 span4096_4282
theorem safe : ∀ m, compatible table m → WeightedBound 4288 m :=
  lastPacked 4288 table 4282 (3,true) z4282 span0_4282 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 4288) table := .leaf _ safe
#print axioms cover
end L50
namespace L54
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,true,3⟩)
  | 3,false => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨1,7989151,930680988116024047194437⟩
def z4270 : P := ⟨3,154532644599250822277693343131551,0⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_4270 : runP table 174 z4096 = some z4270 := by decide +kernel
theorem span0_4270 : runP table 4270 z0 = some z4270 := joinP span0_4096 span4096_4270
theorem safe : ∀ m, compatible table m → WeightedBound 4276 m :=
  lastPacked 4276 table 4270 (3,true) z4270 span0_4270 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 4276) table := .leaf _ safe
#print axioms cover
end L54
end BB6.Agent44Extra51Finite
