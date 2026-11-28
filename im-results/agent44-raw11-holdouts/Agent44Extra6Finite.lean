import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent44Extra6Finite
namespace L0
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => some (some ⟨false,true,3⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨1,8893965892681390958,0⟩
def z8192 : P := ⟨4,142962266571249025023,8190⟩
def z12288 : P := ⟨3,66265209711,147573952589676412925⟩
def z16384 : P := ⟨2,16575889407,151115727451828646838270⟩
def z18289 : P := ⟨4,320438891841006505075024916317583066,0⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_8192 : runP table 4096 z4096 = some z8192 := by decide +kernel
theorem span8192_12288 : runP table 4096 z8192 = some z12288 := by decide +kernel
theorem span12288_16384 : runP table 4096 z12288 = some z16384 := by decide +kernel
theorem span16384_18289 : runP table 1905 z16384 = some z18289 := by decide +kernel
theorem span0_8192 : runP table 8192 z0 = some z8192 := joinP span0_4096 span4096_8192
theorem span8192_16384 : runP table 8192 z8192 = some z16384 := joinP span8192_12288 span12288_16384
theorem span0_16384 : runP table 16384 z0 = some z16384 := joinP span0_8192 span8192_16384
theorem span0_18289 : runP table 18289 z0 = some z18289 := joinP span0_16384 span16384_18289
theorem safe : ∀ m, compatible table m → WeightedBound 18295 m :=
  lastPacked 18295 table 18289 (4,false) z18289 span0_18289 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 18295) table := .leaf _ safe
#print axioms cover
end L0
namespace L23
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none
def z0 : P := startP
def z3685 : P := ⟨5,0,1647030720866924251⟩
theorem span0_3685 : runP table 3685 z0 = some z3685 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 3691 m :=
  lastPacked 3691 table 3685 (5,false) z3685 span0_3685 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 3691) table := .leaf _ safe
#print axioms cover
end L23
namespace L24
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨true,true,0⟩)
  | 4,true => some (some ⟨false,true,0⟩)
  | 5,true => some (some ⟨true,false,4⟩)
  | _,_ => none
def z0 : P := startP
def z3733 : P := ⟨5,0,1647030720866924251⟩
theorem span0_3733 : runP table 3733 z0 = some z3733 := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 3739 m :=
  lastPacked 3739 table 3733 (5,false) z3733 span0_3733 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 3739) table := .leaf _ safe
#print axioms cover
end L24
namespace L46
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨3,1538594384160359748168,5851⟩
def z5357 : P := ⟨5,41,884242885203843053519746939⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_5357 : runP table 1261 z4096 = some z5357 := by decide +kernel
theorem span0_5357 : runP table 5357 z0 = some z5357 := joinP span0_4096 span4096_5357
theorem safe : ∀ m, compatible table m → WeightedBound 5363 m :=
  lastPacked 5363 table 5357 (5,true) z5357 span0_5357 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 5363) table := .leaf _ safe
#print axioms cover
end L46
namespace L47
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,true,4⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨false,true,2⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none
def z0 : P := startP
def z4096 : P := ⟨5,6146554801680882485540,91⟩
def z6303 : P := ⟨5,41,884242885203843053519746939⟩
theorem span0_4096 : runP table 4096 z0 = some z4096 := by decide +kernel
theorem span4096_6303 : runP table 2207 z4096 = some z6303 := by decide +kernel
theorem span0_6303 : runP table 6303 z0 = some z6303 := joinP span0_4096 span4096_6303
theorem safe : ∀ m, compatible table m → WeightedBound 6309 m :=
  lastPacked 6309 table 6303 (5,true) z6303 span0_6303 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 6309) table := .leaf _ safe
#print axioms cover
end L47
end BB6.Agent44Extra6Finite
