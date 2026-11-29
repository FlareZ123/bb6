import Raw36D110Live4AfterE0LE1LB0LF0RF
import Raw36D110Kid23
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29Raw36D110Live3
open BB6Coverage BB6.Agent13BlankDelay
def liveCodes : List Nat := [12,16,17]
theorem child23_identity :
    BB6.Agent29Raw36D110Live8.child 23 =
      BB6.Agent29Raw36D110.b1Child ⟨true,true,5⟩ := by rfl
theorem child23_cover :
    Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
      (BB6.Agent29Raw36D110Live8.child 23) := by
  rw [child23_identity]
  apply Cover.leaf
  intro m hm
  exact BB6.Agent29Raw36D110.kid23_bound m hm
theorem live4_from_live3
    (h : ∀ i ∈ liveCodes,
      Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
        (BB6.Agent29Raw36D110Live8.child i)) :
    ∀ i ∈ BB6.Agent29Raw36D110Live4.liveCodes,
      Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
        (BB6.Agent29Raw36D110Live8.child i) := by
  intro i hi
  simp only [BB6.Agent29Raw36D110Live4.liveCodes,
    List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact h 12 (by decide)
  · exact h 16 (by decide)
  · exact h 17 (by decide)
  · exact child23_cover
theorem parent_cover_from_live3
    (h : ∀ i ∈ liveCodes,
      Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
        (BB6.Agent29Raw36D110Live8.child i)) :
    Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
      BB6.Agent29Raw36D110Live8.parent :=
  BB6.Agent29Raw36D110Live4.parent_cover_from_live4
    (live4_from_live3 h)
theorem live3_count : liveCodes.length = 3 := by decide
#print axioms child23_identity
#print axioms child23_cover
#print axioms live4_from_live3
#print axioms parent_cover_from_live3
#print axioms live3_count
end BB6.Agent29Raw36D110Live3
