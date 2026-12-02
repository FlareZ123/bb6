import Raw55Accepted46
import Raw55LA1ExtraERF
import Raw55LF0LEComplete
import Raw55LF0LAComplete
import Raw55LF0LBComplete
import Raw55LF1LAComplete
import Raw55LF1LBComplete
import Raw55LF1REComplete
import Raw55OLFExtraD

set_option maxRecDepth 550000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55Accepted54
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

/-- Exact union of the accepted 46-child refinement and eight disjoint children. -/
def selected (p : PartialMachine) : Bool :=
  BB6.Agent9Raw55Accepted46.selected p ||
  BB6.Agent9Raw55LA1ExtraERF.selected p ||
  BB6.Agent9Raw55LF0LEComplete.selected p ||
  BB6.Agent9Raw55LF0LAComplete.selected p ||
  BB6.Agent9Raw55LF0LBComplete.selected p ||
  BB6.Agent9Raw55LF1LAComplete.selected p ||
  BB6.Agent9Raw55LF1LBComplete.selected p ||
  BB6.Agent9Raw55LF1REComplete.selected p ||
  BB6.Agent25Raw55OLFExtraD.selected p

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 55000 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · have hb := BB6.Agent9Raw55Accepted46.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LA1ExtraERF.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF0LEComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF0LAComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF0LBComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF1LAComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF1LBComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent9Raw55LF1REComplete.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have hb := BB6.Agent25Raw55OLFExtraD.selected_sound p h m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)
theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 54 := by decide
theorem remaining_count : remaining.length = 217 := by decide

/-- Both E1=1LA and E1=1LF have no residual cylinder in the exact new frontier. -/
def closedE1 (p : PartialMachine) : Bool :=
  decide (p (4,true) = some (some ⟨true,false,0⟩) ∨ p (4,true) = some (some ⟨true,false,5⟩))

theorem closedE1_exhausted : (remaining.filter (fun e => closedE1 e.2)).length = 0 := by decide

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
#print axioms closedE1_exhausted
#print axioms refined
end BB6.Agent9Raw55Accepted54
