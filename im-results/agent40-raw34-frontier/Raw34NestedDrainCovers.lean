import Raw34NestedDrain
import Raw34TripleNestedDrain
import WeightedTNF

namespace BB6.Agent40Raw34NestedDrain
open BB6Coverage BB6.Agent13BlankDelay
theorem cover (s b e : Bool) (B : Nat) : Cover (WeightedBound B) (p s b e) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never s b e m hm))
#print axioms cover
end BB6.Agent40Raw34NestedDrain

namespace BB6.Agent40Raw34TripleNestedDrain
open BB6Coverage BB6.Agent13BlankDelay
theorem cover (s : Bool) (B : Nat) : Cover (WeightedBound B) (p s) :=
  Cover.leaf _ (fun m hm => weighted_never B m (never s m hm))
#print axioms cover
end BB6.Agent40Raw34TripleNestedDrain
