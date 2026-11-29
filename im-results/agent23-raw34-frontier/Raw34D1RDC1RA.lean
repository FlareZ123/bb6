import Raw34D1RDC1RAPlan
import Raw34D1RDC1RAA1Code6
import Raw34D1RDC1RAA1Code12
import Raw34D1RDC1RAA1Code14
import Raw34D1RDC1RAA1Code18
import Raw34D1RDC1RAA1Code24

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent23Raw34D1RDC1RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan
open BB6.Agent23Raw34D1RDC1RAPlan

theorem cover : Cover (WeightedBound 431) parent := by
  apply cover_from_live
  intro a ha
  simp only [live,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact BB6.Agent23Raw34D1RDC1RAA1Code6.cover
  · exact BB6.Agent23Raw34D1RDC1RAA1Code12.cover
  · exact BB6.Agent23Raw34D1RDC1RAA1Code14.cover
  · exact BB6.Agent23Raw34D1RDC1RAA1Code18.cover
  · exact BB6.Agent23Raw34D1RDC1RAA1Code24.cover

#print axioms cover
end BB6.Agent23Raw34D1RDC1RA
