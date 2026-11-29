import Raw55OLF0RAData
import Raw55OLF0RBData
import Raw55OLF0RCData
import Raw55OLF0REData
import Raw55OLF0RFData
import Raw55OLF1RCData
import Raw55OLF0LDData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw55OLF
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

def selected (p : PartialMachine) : Bool :=
  equalTable p BB6.Agent9Raw55OLF0RAAudit.olf0raParent ||
  equalTable p BB6.Agent9Raw55OLF0RBAudit.olf0rbParent ||
  equalTable p BB6.Agent9Raw55OLF0RCAudit.olf0rcParent ||
  equalTable p BB6.Agent9Raw55OLF0REAudit.olf0reParent ||
  equalTable p BB6.Agent9Raw55OLF0RFAudit.olf0rfParent ||
  equalTable p BB6.Agent9Raw55OLF1RCAudit.olf1rcParent ||
  equalTable p BB6.Agent9Raw55OLF0LDAudit.olf0ldParent

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55OLF0RAAudit.olf0raParent_root BB6.Agent9Raw55OLF0RAAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55OLF0RBAudit.olf0rbParent_root BB6.Agent9Raw55OLF0RBAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55OLF0RCAudit.olf0rcParent_root BB6.Agent9Raw55OLF0RCAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55OLF0REAudit.olf0reParent_root BB6.Agent9Raw55OLF0REAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55OLF0RFAudit.olf0rfParent_root BB6.Agent9Raw55OLF0RFAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55OLF1RCAudit.olf1rcParent_root BB6.Agent9Raw55OLF1RCAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55OLF0LDAudit.olf0ldParent_root BB6.Agent9Raw55OLF0LDAudit.all_branch m hm

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)

theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 7 := by decide
theorem remaining_count : remaining.length = 264 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 7014 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms BB6.Agent9Raw55OLF0RAAudit.all_branch
#print axioms BB6.Agent9Raw55OLF0RBAudit.all_branch
#print axioms BB6.Agent9Raw55OLF0RCAudit.all_branch
#print axioms BB6.Agent9Raw55OLF0REAudit.all_branch
#print axioms BB6.Agent9Raw55OLF0RFAudit.all_branch
#print axioms BB6.Agent9Raw55OLF1RCAudit.all_branch
#print axioms BB6.Agent9Raw55OLF0LDAudit.all_branch
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent25Raw55OLF
