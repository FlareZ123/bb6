import E0ZeroREJoin
import E0ZREE1OneLA
import E0ZREE1OneRA
import E0ZREE1ZeroRB
import E0ZREE1OneRB
import E0ZREE1ZeroRC
import E0ZREE1OneRC
import E0ZREE1ZeroRD
import E0ZREE1OneRD
import E0ZREE1ZeroLF
import E0ZREE1ZeroRF
import E0ZREE1OneLF
import E0ZREE1OneRF
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50E0ZREComplete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent34E0ZRE

/-- All twelve hard E1 branches, with the exact source-compiled 7014 bounds. -/
theorem hard : HardBounds := by
  intro c hc m hm
  simp only [hardMoves,List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BB6.Agent34E0ZRE.ZeroLF.E0ZREE1ZeroLF.closed m hm
  · exact BB6.Agent34E0ZRE.ZeroRB.E0ZREE1ZeroRB.closed m hm
  · exact BB6.Agent34E0ZRE.ZeroRC.E0ZREE1ZeroRC.closed m hm
  · exact BB6.Agent34E0ZRE.ZeroRD.E0ZREE1ZeroRD.closed m hm
  · exact BB6.Agent34E0ZRE.ZeroRF.E0ZREE1ZeroRF.closed m hm
  · exact BB6.Agent34E0ZRE.OneLA.E0ZREE1OneLA.closed m hm
  · exact BB6.Agent34E0ZRE.OneLF.E0ZREE1OneLF.closed m hm
  · exact BB6.Agent34E0ZRE.OneRA.E0ZREE1OneRA.closed m hm
  · exact BB6.Agent34E0ZRE.OneRB.E0ZREE1OneRB.closed m hm
  · exact BB6.Agent34E0ZRE.OneRC.E0ZREE1OneRC.closed m hm
  · exact BB6.Agent34E0ZRE.OneRD.E0ZREE1OneRD.closed m hm
  · exact BB6.Agent34E0ZRE.OneRF.E0ZREE1OneRF.closed m hm

theorem complete : ∀ m, compatible parent m → WeightedBound 7014 m :=
  closed_conditional hard
#print axioms hard
#print axioms complete
end BB6.Agent50E0ZREComplete
