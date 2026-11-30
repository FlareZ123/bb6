import Raw34RecursiveCarry
import WeightedTNF

namespace BB6.Agent40Raw34RecursiveCarryCover
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent40Raw34RecursiveCarry

/-- The new nonhalting family can be consumed at ANY weighted threshold. -/
theorem cover (e c w : Bool) (B : Nat) : Cover (WeightedBound B) (p e c w) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never e c w m hm))

#print axioms cover
end BB6.Agent40Raw34RecursiveCarryCover
