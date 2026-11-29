import Raw34SparseEndgameCover
import Raw34PairSparseWeighted

namespace BB6.Agent40Raw34SparseEndgame
open BB6Coverage BB6.Agent13BlankDelay

theorem pair_cover : Cover (WeightedBound 133) parent :=
  parent_weighted 133 (by decide) cover

theorem conjugate_cover : Cover (WeightedBound 133) conjugateParent :=
  conjugate_weighted 133 (by decide) cover

#print axioms pair_cover
#print axioms conjugate_cover
end BB6.Agent40Raw34SparseEndgame
