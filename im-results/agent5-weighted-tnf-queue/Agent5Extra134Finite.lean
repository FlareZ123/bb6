import FastPhaseTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent5PhaseTree
open BB6Coverage.Agent13PackedZipper BB6.Agent5FastPhaseTree
namespace BB6.Agent5Extra134Finite

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,false,0⟩)
  | 2,true => some (some ⟨true,false,5⟩)
  | 3,false => some (some ⟨true,false,0⟩)
  | 3,true => some (some ⟨false,true,3⟩)
  | 4,true => some (some ⟨false,false,2⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none
def z : P := ⟨4,15777996,129887605⟩
theorem trace : runP table 1694 startP = some z := by decide +kernel
theorem safe : ∀ m, compatible table m → WeightedBound 1700 m :=
  lastPacked 1700 table 1694 (4,false) z trace (by decide) (by decide) (by decide) (by decide) (by decide)
theorem cover : Cover (WeightedBound 1700) table := .leaf _ safe
#print axioms trace
#print axioms cover
end BB6.Agent5Extra134Finite
