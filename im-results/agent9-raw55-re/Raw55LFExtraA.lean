import Raw55LF0LFData
import Raw55LF0RBData
import Raw55LF0RCData
import Raw55LF1LFData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LFExtraA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

abbrev p0LF := BB6.Agent9Raw55LF0LFAudit.lf0lfParent
abbrev p0RB := BB6.Agent9Raw55LF0RBAudit.lf0rbParent
abbrev p0RC := BB6.Agent9Raw55LF0RCAudit.lf0rcParent
abbrev p1LF := BB6.Agent9Raw55LF1LFAudit.lf1lfParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p0LF || equalTable p p0RB || equalTable p p0RC || equalTable p p1LF

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h)
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF0LFAudit.lf0lfParent_root BB6.Agent9Raw55LF0LFAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF0RBAudit.lf0rbParent_root BB6.Agent9Raw55LF0RBAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF0RCAudit.lf0rcParent_root BB6.Agent9Raw55LF0RCAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF1LFAudit.lf1lfParent_root BB6.Agent9Raw55LF1LFAudit.all_branch m hm

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)

theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 4 := by decide

theorem remaining_count : remaining.length = 267 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 7014 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms BB6.Agent9Raw55LF0LFAudit.all_branch
#print axioms BB6.Agent9Raw55LF0RBAudit.all_branch
#print axioms BB6.Agent9Raw55LF0RCAudit.all_branch
#print axioms BB6.Agent9Raw55LF1LFAudit.all_branch
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55LFExtraA
