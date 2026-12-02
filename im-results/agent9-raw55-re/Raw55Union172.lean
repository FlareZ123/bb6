import Raw55Union171
import Raw55OLFUnion
import Raw55OLFExtraC
import Raw55OLFExtraD

set_option maxRecDepth 550000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55Union172
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected (p : PartialMachine) : Bool :=
  BB6.Agent25Raw55OLFUnion.selected p ||
  BB6.Agent25Raw55OLFExtraC.selected p ||
  BB6.Agent25Raw55OLFExtraD.selected p

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact BB6.Agent25Raw55OLFUnion.selected_sound p h m hm
  · exact BB6.Agent25Raw55OLFExtraC.selected_sound p h m hm
  · exact BB6.Agent25Raw55OLFExtraD.selected_sound p h m hm

def removed := BB6.Agent9Raw55Union171.remaining.filter
  (fun e => selected e.2)

def remaining := BB6.Agent9Raw55Union171.remaining.filter
  (fun e => !selected e.2)

theorem partition_count_join : removed.length + remaining.length = 95 := by decide

theorem selected_exhausted_join :
    remaining.all (fun e => !selected e.2) = true := by decide

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 100006 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55Union171.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true =>
      have hb := selected_sound e.2 hh m hq
      exact Or.inl (by intro k d hk hd; exact Nat.le_trans (hb k d hk hd) (by decide))

#eval removed.length
#eval remaining.length
#print axioms selected_sound
#print axioms partition_count_join
#print axioms selected_exhausted_join
#print axioms refined_join
end BB6.Agent9Raw55Union172
