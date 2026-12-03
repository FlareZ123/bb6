import Raw55Union170
import Raw55ZeroRDFull
import Raw55LAOLFLFUnion
import Raw55OLFExtraD

set_option maxRecDepth 550000
set_option maxHeartbeats 0

namespace BB6.Agent9Raw55Union172
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def after_zero_rd := BB6.Agent9Raw55Union170.remaining.filter
  (fun e => !BB6.Agent9Raw55ZeroRDFull.selected e.2)

theorem zero_rd_removed_count :
    (BB6.Agent9Raw55Union170.remaining.filter
      (fun e => BB6.Agent9Raw55ZeroRDFull.selected e.2)).length = 6 := by decide

theorem after_zero_rd_count : after_zero_rd.length = 95 := by decide

def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55LAOLFLFUnion.selected p ||
  BB6.Agent25Raw55OLFExtraD.selected p

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 13000 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with h | h
  · exact BB6.Agent9Raw55LAOLFLFUnion.selected_sound p h m hm
  · have hb := BB6.Agent25Raw55OLFExtraD.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

def removed := after_zero_rd.filter (fun e => selected e.2)
def remaining := after_zero_rd.filter (fun e => !selected e.2)

theorem partition_count_join : removed.length + remaining.length = 95 := by decide

theorem selected_exhausted_join :
    remaining.all (fun e => !selected e.2) = true := by decide

theorem refined_join (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 100006 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent9Raw55Union170.refined_join m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hz : BB6.Agent9Raw55ZeroRDFull.selected e.2 with
    | true =>
      have hb := BB6.Agent9Raw55ZeroRDFull.selected_sound e.2 hz m hq
      exact Or.inl (by intro k d hk hd; exact Nat.le_trans (hb k d hk hd) (by decide))
    | false =>
      cases hs : selected e.2 with
      | true =>
        have hb := selected_sound e.2 hs m hq
        exact Or.inl (by intro k d hk hd; exact Nat.le_trans (hb k d hk hd) (by decide))
      | false =>
        exact Or.inr ⟨e,List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨he,by simp [hz]⟩,by simp [hs]⟩,hq⟩

#eval after_zero_rd.length
#eval removed.length
#eval remaining.length
#print axioms zero_rd_removed_count
#print axioms after_zero_rd_count
#print axioms selected_sound
#print axioms partition_count_join
#print axioms selected_exhausted_join
#print axioms refined_join
end BB6.Agent9Raw55Union172
