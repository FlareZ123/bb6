import Raw55LA10LCData
import Raw55LA10RCData
import Raw55LA10REData
import Raw55LA11RDData
import Raw55LA11RCData
import Raw55LA11LEData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55LA1ExtraA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)

abbrev p0 := BB6.Agent9Raw55LA10LCAudit.la10lcParent
abbrev p1 := BB6.Agent9Raw55LA10RCAudit.la10rcParent
abbrev p2 := BB6.Agent9Raw55LA10REAudit.la10reParent
abbrev p3 := BB6.Agent9Raw55LA11RDAudit.la11rdParent
abbrev p4 := BB6.Agent9Raw55LA11RCAudit.la11rcParent
abbrev p5 := BB6.Agent9Raw55LA11LEAudit.la11leParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p0 || equalTable p p1 || equalTable p p2 || equalTable p p3 || equalTable p p4 || equalTable p p5

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA10LCAudit.la10lcParent_root BB6.Agent9Raw55LA10LCAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA10RCAudit.la10rcParent_root BB6.Agent9Raw55LA10RCAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA10REAudit.la10reParent_root BB6.Agent9Raw55LA10REAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA11RDAudit.la11rdParent_root BB6.Agent9Raw55LA11RDAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA11RCAudit.la11rcParent_root BB6.Agent9Raw55LA11RCAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)
  · have he := equalTable_sound h
    rw [he] at hm
    have hb := quotientSafe BB6.Agent9Raw55LA11LEAudit.la11leParent_root BB6.Agent9Raw55LA11LEAudit.all_branch m hm
    intro k d hk hd
    exact Nat.le_trans (hb k d hk hd) (by decide)

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)
theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 6 := by decide
theorem remaining_count : remaining.length = 265 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 7014 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl (by intro k d hk hd; exact Nat.le_trans (h k d hk hd) (by decide))
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms BB6.Agent9Raw55LA10LCAudit.all_branch
#print axioms BB6.Agent9Raw55LA10RCAudit.all_branch
#print axioms BB6.Agent9Raw55LA10REAudit.all_branch
#print axioms BB6.Agent9Raw55LA11RDAudit.all_branch
#print axioms BB6.Agent9Raw55LA11RCAudit.all_branch
#print axioms BB6.Agent9Raw55LA11LEAudit.all_branch
#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55LA1ExtraA
