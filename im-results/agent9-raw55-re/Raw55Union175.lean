import Raw55Union174
import Raw55OLFBatch1LBFinal

set_option maxRecDepth 550000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55Union175
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected := BB6.Agent9Raw55OLFBatch1LBFinal.selected
def removed := BB6.Agent9Raw55Union174.remaining.filter (fun e => selected e.2)
def remaining := BB6.Agent9Raw55Union174.remaining.filter (fun e => !selected e.2)

theorem removed_count : removed.length = 1 := by decide
theorem remaining_count : remaining.length = 79 := by decide

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 100006 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55Union174.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hs : selected e.2 with
    | true =>
      have hb := BB6.Agent9Raw55OLFBatch1LBFinal.selected_sound e.2 hs m hq
      exact Or.inl (by intro k d hk hd; exact Nat.le_trans (hb k d hk hd) (by decide))
    | false =>
      exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hs]⟩,hq⟩

#print axioms removed_count
#print axioms remaining_count
#print axioms refined_join
end BB6.Agent9Raw55Union175
