import Raw34PairD1LF_F0LDDepth6Data
import WeightedFirstOneCover
import WeightedSymmetry
import WeightedTNF

namespace BB6.Agent40Raw34SparseEndgame
open BB6Coverage BB6.Agent50Raw34Plan BB6.Agent13BlankDelay BB6.Agent16WeightedSymmetry

abbrev parent := BB6.Agent40Raw34PairD1LF_F0LDDepth6Data.parent

def conjugateParent : PartialMachine := table [21,0,22,0,11,0,16,6,5,0,0,0]
abbrev ef : StatePerm := swapStates (4 : Fin 6) 5

theorem parent_eq : parent = table [21,0,22,0,11,0,16,7,0,0,5,0] := rfl

theorem conjugate_eq : renamePartial ef conjugateParent = parent :=
  sameTable_sound _ _ (by decide +kernel)

theorem parent_weighted (B : Nat) (hB : 133 ≤ B)
    (h : Cover (DecidedBelow 128) parent) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm k d hk hd
  have hw : WeightedBound 133 m := weighted_of_margin 133 m (h.sound m hm) (by decide)
  exact Nat.le_trans (hw k d hk hd) hB

theorem conjugate_weighted (B : Nat) (hB : 133 ≤ B)
    (h : Cover (DecidedBelow 128) parent) : Cover (WeightedBound B) conjugateParent :=
  .leaf _ (weighted_cover_transport B ef (by decide) conjugate_eq (parent_weighted B hB h).sound)

#print axioms parent_eq
#print axioms conjugate_eq
#print axioms parent_weighted
#print axioms conjugate_weighted
end BB6.Agent40Raw34SparseEndgame
