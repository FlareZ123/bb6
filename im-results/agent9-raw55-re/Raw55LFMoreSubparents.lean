import Raw55LF0LCData
import Raw55LF1LCData
import Raw55LF0RFData
import Raw55LF1RDData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LFMore
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

abbrev p0LC := BB6.Agent9Raw55LF0LCAudit.lf0lcParent
abbrev p1LC := BB6.Agent9Raw55LF1LCAudit.lf1lcParent
abbrev p0RF := BB6.Agent9Raw55LF0RFAudit.lf0rfParent
abbrev p1RD := BB6.Agent9Raw55LF1RDAudit.lf1rdParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p0LC || equalTable p p1LC || equalTable p p0RF || equalTable p p1RD

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h)
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF0LCAudit.lf0lcParent_root BB6.Agent9Raw55LF0LCAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF1LCAudit.lf1lcParent_root BB6.Agent9Raw55LF1LCAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF0RFAudit.lf0rfParent_root BB6.Agent9Raw55LF0RFAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LF1RDAudit.lf1rdParent_root BB6.Agent9Raw55LF1RDAudit.all_branch m hm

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

#print axioms BB6.Agent9Raw55LF0LCAudit.all_branch
#print axioms BB6.Agent9Raw55LF1LCAudit.all_branch
#print axioms BB6.Agent9Raw55LF0RFAudit.all_branch
#print axioms BB6.Agent9Raw55LF1RDAudit.all_branch
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55LFMore
