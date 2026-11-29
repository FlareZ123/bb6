import Raw55LA10LAData
import Raw55LA10LEData
import Raw55LA10RAData
import Raw55LA10RFData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LA1ExtraB
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

abbrev p0 := BB6.Agent9Raw55LA10LAAudit.la10laParent
abbrev p1 := BB6.Agent9Raw55LA10LEAudit.la10leParent
abbrev p2 := BB6.Agent9Raw55LA10RAAudit.la10raParent
abbrev p3 := BB6.Agent9Raw55LA10RFAudit.la10rfParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p0 || equalTable p p1 || equalTable p p2 || equalTable p p3

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA10LAAudit.la10laParent_root BB6.Agent9Raw55LA10LAAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA10LEAudit.la10leParent_root BB6.Agent9Raw55LA10LEAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA10RAAudit.la10raParent_root BB6.Agent9Raw55LA10RAAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA10RFAudit.la10rfParent_root BB6.Agent9Raw55LA10RFAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)
theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 4 := by decide
theorem remaining_count : remaining.length = 267 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 7014 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl (by intro k d hk hd; exact Nat.le_trans (h k d hk hd) (by decide))
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms BB6.Agent9Raw55LA10LAAudit.all_branch
#print axioms BB6.Agent9Raw55LA10LEAudit.all_branch
#print axioms BB6.Agent9Raw55LA10RAAudit.all_branch
#print axioms BB6.Agent9Raw55LA10RFAudit.all_branch
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55LA1ExtraB
