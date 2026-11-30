import Raw34DrainInstantiations
import WeightedTNF
namespace BB6.Agent40Raw34DrainInstantiations
open BB6Coverage BB6.Agent13BlankDelay
theorem ab_cover (s h e : Bool) (B : Nat) : Cover (WeightedBound B) (pAB s h e) :=
  Cover.leaf _ (fun m hm => weighted_never B m (neverAB s h e m hm))
theorem loop_cover (s : Bool) (B : Nat) : Cover (WeightedBound B) (pLoop s) :=
  Cover.leaf _ (fun m hm => weighted_never B m (neverLoop s m hm))
theorem zig_cover (s : Bool) (B : Nat) : Cover (WeightedBound B) (pZig s) :=
  Cover.leaf _ (fun m hm => weighted_never B m (neverZig s m hm))
#print axioms ab_cover
#print axioms loop_cover
#print axioms zig_cover
end BB6.Agent40Raw34DrainInstantiations
