import Raw55Union176
import Raw55XBatchA
import Raw55XBatchB
import Raw55XBatchC
import Raw55XBatchE

set_option maxRecDepth 550000
set_option maxHeartbeats 0

namespace BB6.Agent25Raw55Union177
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55XBatchA.selected p ||
  BB6.Agent9Raw55XBatchB.selected p ||
  BB6.Agent9Raw55XBatchC.selected p ||
  BB6.Agent9Raw55XBatchE.selected p

def removed := BB6.Agent25Raw55Union176.remaining.filter (fun e => selected e.2)
def remaining := BB6.Agent25Raw55Union176.remaining.filter (fun e => !selected e.2)

theorem removed_count : removed.length = 9 := by decide
theorem remaining_count : remaining.length = 65 := by decide

theorem selected_sound_join (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 84192029983184729 m := by
  simp only [selected,Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h)
  · have hb := BB6.Agent9Raw55XBatchA.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55XBatchB.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55XBatchC.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55XBatchE.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 84192029983184729 m ∨
      ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Union176.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hs : selected e.2 with
    | true => exact Or.inl (selected_sound_join e.2 hs m hq)
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hs]⟩,hq⟩

theorem residual_roots :
    remaining.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide

theorem cover_of_remaining {B : Nat} (hB : 84192029983184729 ≤ B)
    (h : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) BB6.Agent25Raw55Cut.parent := by
  refine Cover.leaf _ ?_
  intro m hm
  rcases refined_join m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) hB
  · have hf := of_decide_eq_true (List.all_eq_true.mp residual_roots e he)
    exact quotientSafe hf (h e he).sound m hq

#eval removed.length
#eval remaining.length
#print axioms removed_count
#print axioms remaining_count
#print axioms selected_sound_join
#print axioms refined_join
#print axioms residual_roots
#print axioms cover_of_remaining
end BB6.Agent25Raw55Union177
