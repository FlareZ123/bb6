import H272CutFull
import Raw133A30Neighbor

namespace BB6.Agent30Raw133Join
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt

theorem h272_cover : Cover (WeightedBound (2^280)) H272Raw133Adapter.leafTable :=
  H272CutFull.cover _ (Nat.le_refl _)

theorem three_hole_cover : Cover (WeightedBound (2^280)) BB6.Agent30Raw133Neighbor.parent :=
  BB6.Agent30Raw133Neighbor.parent_cover_of_h272 _ (by decide +kernel) h272_cover

#print axioms h272_cover
#print axioms three_hole_cover
end BB6.Agent30Raw133Join
