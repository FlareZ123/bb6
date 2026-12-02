import Raw55Union170
import Raw55ZeroRDFull

set_option maxRecDepth 550000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55Union171
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55ZeroRDFull.selected p

def remaining := BB6.Agent9Raw55Union170.remaining.filter
  (fun e => !selected e.2)

theorem removed_count_join :
    (BB6.Agent9Raw55Union170.remaining.filter
      (fun e => selected e.2)).length = 6 := by decide

theorem remaining_count_join : remaining.length = 95 := by decide

theorem zero_rd_exhausted_join :
    remaining.all (fun e => !selected e.2) = true := by decide

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 100006 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55Union170.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true =>
      have hb := BB6.Agent9Raw55ZeroRDFull.selected_sound e.2 hh m hq
      exact Or.inl (by intro k d hk hd; exact Nat.le_trans (hb k d hk hd) (by decide))

#print axioms removed_count_join
#print axioms remaining_count_join
#print axioms zero_rd_exhausted_join
#print axioms refined_join
end BB6.Agent9Raw55Union171
