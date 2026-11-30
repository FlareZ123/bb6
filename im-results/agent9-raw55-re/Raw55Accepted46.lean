import Raw55LAOLFLFUnion
import Raw55LA1ExtraD
import Raw55LA1ExtraERA
import Raw55LA1ExtraF
import Raw55LF0RAComplete
import Raw55LF1RAComplete

set_option maxRecDepth 130000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55Accepted46
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55LAOLFLFUnion.selected p ||
  BB6.Agent9Raw55LA1ExtraD.selected p ||
  BB6.Agent9Raw55LA1ExtraERA.selected p ||
  BB6.Agent9Raw55LA1ExtraF.selected p ||
  BB6.Agent9Raw55LF0RAComplete.selected p ||
  BB6.Agent9Raw55LF1RAComplete.selected p

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 55000 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · have hb := BB6.Agent9Raw55LAOLFLFUnion.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LA1ExtraD.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LA1ExtraERA.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LA1ExtraF.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF0RAComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF1RAComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)
theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 46 := by decide
theorem remaining_count : remaining.length = 225 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 55000 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl (by intro k d hk hd; exact Nat.le_trans (h k d hk hd) (by decide))
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55Accepted46
