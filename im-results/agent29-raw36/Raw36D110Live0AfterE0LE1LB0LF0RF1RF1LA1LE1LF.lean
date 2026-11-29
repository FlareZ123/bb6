import Raw36D110Live3AfterE0LE1LB0LF0RF1RF
import Raw36D110Kid12
import Raw36D110Kid16
import Raw36D110Kid17
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent29Raw36D110Live0
open BB6Coverage BB6.Agent13BlankDelay
def liveCodes : List Nat := []
theorem child12_identity :
    BB6.Agent29Raw36D110Live8.child 12 =
      BB6.Agent29Raw36D110.b1Child ⟨true,false,0⟩ := by rfl
theorem child12_cover :
    Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
      (BB6.Agent29Raw36D110Live8.child 12) := by
  rw [child12_identity]
  apply Cover.leaf
  intro m hm
  exact BB6.Agent29Raw36D110.kid12_bound m hm
theorem child16_identity :
    BB6.Agent29Raw36D110Live8.child 16 =
      BB6.Agent29Raw36D110.b1Child ⟨true,false,4⟩ := by rfl
theorem child16_cover :
    Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
      (BB6.Agent29Raw36D110Live8.child 16) := by
  rw [child16_identity]
  apply Cover.leaf
  intro m hm
  exact BB6.Agent29Raw36D110.kid16_bound m hm
theorem child17_identity :
    BB6.Agent29Raw36D110Live8.child 17 =
      BB6.Agent29Raw36D110.b1Child ⟨true,false,5⟩ := by rfl
theorem child17_cover :
    Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
      (BB6.Agent29Raw36D110Live8.child 17) := by
  rw [child17_identity]
  apply Cover.leaf
  intro m hm
  exact BB6.Agent29Raw36D110.kid17_bound m hm
theorem live3_from_live0 :
    ∀ i ∈ BB6.Agent29Raw36D110Live3.liveCodes,
      Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
        (BB6.Agent29Raw36D110Live8.child i) := by
  intro i hi
  simp only [BB6.Agent29Raw36D110Live3.liveCodes,
    List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact child12_cover
  · exact child16_cover
  · exact child17_cover
theorem parent_cover_from_live0 :
    Cover (WeightedBound BB6.Agent29Raw36D110Live8.B)
      BB6.Agent29Raw36D110Live8.parent :=
  BB6.Agent29Raw36D110Live3.parent_cover_from_live3 live3_from_live0
theorem live0_count : liveCodes.length = 0 := by decide
#print axioms child12_identity
#print axioms child12_cover
#print axioms child16_identity
#print axioms child16_cover
#print axioms child17_identity
#print axioms child17_cover
#print axioms live3_from_live0
#print axioms parent_cover_from_live0
#print axioms live0_count
end BB6.Agent29Raw36D110Live0
