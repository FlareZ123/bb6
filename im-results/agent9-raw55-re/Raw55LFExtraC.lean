import Raw55LF0RAData
import Raw55LF1RAData
import Raw55LF1REData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LFExtraC
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

abbrev p0RA := BB6.Agent9Raw55LF0RAAudit.lf0raParent
abbrev p1RA := BB6.Agent9Raw55LF1RAAudit.lf1raParent
abbrev p1RE := BB6.Agent9Raw55LF1REAudit.lf1reParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p0RA || equalTable p p1RA || equalTable p p1RE

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 45000 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with ((h | h) | h)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LF0RAAudit.lf0raParent_root BB6.Agent9Raw55LF0RAAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LF1RAAudit.lf1raParent_root BB6.Agent9Raw55LF1RAAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LF1REAudit.lf1reParent_root BB6.Agent9Raw55LF1REAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)

theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 3 := by decide

theorem remaining_count : remaining.length = 268 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 45000 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · left
    intro k d hk hd
    exact Nat.le_trans (h k d hk hd) (by decide)
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms BB6.Agent9Raw55LF0RAAudit.all_branch
#print axioms BB6.Agent9Raw55LF1RAAudit.all_branch
#print axioms BB6.Agent9Raw55LF1REAudit.all_branch
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55LFExtraC
