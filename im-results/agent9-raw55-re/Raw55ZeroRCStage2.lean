import Raw55Z0REData
import Raw55Z0RFData
import Raw55Z1LAData
import Raw55Z1LCData
import Raw55Z1RDData
import Raw55Z1LBData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent9Raw55ZeroRCStage2
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent25Raw55Progress (equalTable equalTable_sound)
abbrev p0 := BB6.Agent9Raw55Z0REAudit.z0reParent
abbrev p1 := BB6.Agent9Raw55Z0RFAudit.z0rfParent
abbrev p2 := BB6.Agent9Raw55Z1LAAudit.z1laParent
abbrev p3 := BB6.Agent9Raw55Z1LCAudit.z1lcParent
abbrev p4 := BB6.Agent9Raw55Z1RDAudit.z1rdParent
abbrev p5 := BB6.Agent9Raw55Z1LBAudit.z1lbParent

def selected (p : PartialMachine) : Bool :=
  equalTable p p0 || equalTable p p1 || equalTable p p2 || equalTable p p3 || equalTable p p4 || equalTable p p5

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55Z0REAudit.z0reParent_root BB6.Agent9Raw55Z0REAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55Z0RFAudit.z0rfParent_root BB6.Agent9Raw55Z0RFAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55Z1LAAudit.z1laParent_root BB6.Agent9Raw55Z1LAAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55Z1LCAudit.z1lcParent_root BB6.Agent9Raw55Z1LCAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55Z1RDAudit.z1rdParent_root BB6.Agent9Raw55Z1RDAudit.all_branch m hm
  · have he := equalTable_sound h
    rw [he] at hm
    exact quotientSafe BB6.Agent9Raw55Z1LBAudit.z1lbParent_root BB6.Agent9Raw55Z1LBAudit.all_branch m hm

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)

theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 6 := by decide
theorem remaining_count : remaining.length = 265 := by decide

theorem refined (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :
    WeightedBound 7014 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩
  · exact Or.inl h
  · cases hh : selected e.2 with
    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩
    | true => exact Or.inl (selected_sound e.2 hh m hq)

#print axioms selected_sound
#print axioms removed_count
#print axioms remaining_count
#print axioms refined
end BB6.Agent9Raw55ZeroRCStage2
