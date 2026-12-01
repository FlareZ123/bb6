import Raw55LB1C0RDData
import Raw55LB1C1RDData
import Raw55LB1C0LDData
import Raw55LB1C0RCData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LB1BatchA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

abbrev p0RD := BB6.Agent9Raw55LB1C0RDAudit.lb1c0rdParent
abbrev p1RD := BB6.Agent9Raw55LB1C1RDAudit.lb1c1rdParent
abbrev p0LD := BB6.Agent9Raw55LB1C0LDAudit.lb1c0ldParent
abbrev p0RC := BB6.Agent9Raw55LB1C0RCAudit.lb1c0rcParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p0RD || equalTable p p1RD || equalTable p p0LD || equalTable p p0RC

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 55000 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h)
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LB1C0RDAudit.lb1c0rdParent_root BB6.Agent9Raw55LB1C0RDAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LB1C1RDAudit.lb1c1rdParent_root BB6.Agent9Raw55LB1C1RDAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LB1C0LDAudit.lb1c0ldParent_root BB6.Agent9Raw55LB1C0LDAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55LB1C0RCAudit.lb1c0rcParent_root BB6.Agent9Raw55LB1C0RCAudit.all_branch m hm

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)
theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 4 := by decide
theorem remaining_count : remaining.length = 267 := by decide

theorem refined (m : Machine) (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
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
end BB6.Agent9Raw55LB1BatchA
