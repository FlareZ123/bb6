import Raw46PackedRootSix
import Raw46Packed0LEJoin
import Raw46Packed1LAJoin
import Raw46Packed1LEJoin
import Raw46Packed1REJoin

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent12Raw46

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit

/-- All four remaining child premises are discharged by exact zero-frontier
packed joins. Each child table is definitionally the corresponding root move. -/
theorem packed_residual_covers :
    ∀ mv ∈ packedResidual, Cover (WeightedBound 120000) (child mv) := by
  intro mv hmv
  rw [packedResidual_exact] at hmv
  simp at hmv
  rcases hmv with rfl | rfl | rfl | rfl
  · exact BB6.Agent12Raw46Packed0LE.cover
  · exact BB6.Agent12Raw46Packed1LA.cover
  · exact BB6.Agent12Raw46Packed1LE.cover
  · exact BB6.Agent12Raw46Packed1RE.cover

/-- Unconditional Raw46 seven-hole Cover, including all translated cycles,
all first-halt transitions and all ten canonical ordinary child families. -/
theorem cover : Cover (WeightedBound 120000) parent :=
  cover_of_packed_four packed_residual_covers

#check cover
#print axioms packed_residual_covers
#print axioms cover

end BB6.Agent12Raw46
