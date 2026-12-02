import Raw133_0Rd_1Rd
import Raw133OneRdLiteral

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent17Raw133OneRdAccepted
open BB6Coverage BB6.Agent13BlankDelay

/-- The receiving literal, not merely a theorem-name match. -/
theorem cover : Cover (WeightedBound 1000) BB6.Agent17Raw133OneRdLiteral.literal :=
  BB6.Agent17Raw133OneRdLiteral.to_literal BB6.Agent1Raw133_0Rd_1Rd.parent_cover

/-- Exact hypothesis of the existing seven-hole nine-child join. -/
theorem child_cover : Cover (WeightedBound 1000)
    (BB6.Agent17Raw133E0RDJoin.d1Child ⟨true,true,3⟩) :=
  BB6.Agent17Raw133OneRdLiteral.to_child BB6.Agent1Raw133_0Rd_1Rd.parent_cover

#print axioms cover
#print axioms child_cover
end BB6.Agent17Raw133OneRdAccepted
