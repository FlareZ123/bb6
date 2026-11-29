import Raw55LF1LEData
import Raw55LF1RBData
import Raw55LF1RCData
import Raw55LF1RFData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LFExtraB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

abbrev p1LE := BB6.Agent9Raw55LF1LEAudit.lf1leParent
abbrev p1RB := BB6.Agent9Raw55LF1RBAudit.lf1rbParent
abbrev p1RC := BB6.Agent9Raw55LF1RCAudit.lf1rcParent
abbrev p1RF := BB6.Agent9Raw55LF1RFAudit.lf1rfParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p1LE || equalTable p p1RB || equalTable p p1RC || equalTable p p1RF

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 13000 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LF1LEAudit.lf1leParent_root BB6.Agent9Raw55LF1LEAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LF1RBAudit.lf1rbParent_root BB6.Agent9Raw55LF1RBAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LF1RCAudit.lf1rcParent_root BB6.Agent9Raw55LF1RCAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LF1RFAudit.lf1rfParent_root BB6.Agent9Raw55LF1RFAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)

theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 4 := by decide

theorem remaining_count : remaining.length = 267 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 13000 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · left
    intro k d hk hd
    exact Nat.le_trans (h k d hk hd) (by decide)
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms BB6.Agent9Raw55LF1LEAudit.all_branch
#print axioms BB6.Agent9Raw55LF1RBAudit.all_branch
#print axioms BB6.Agent9Raw55LF1RCAudit.all_branch
#print axioms BB6.Agent9Raw55LF1RFAudit.all_branch
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55LFExtraB
