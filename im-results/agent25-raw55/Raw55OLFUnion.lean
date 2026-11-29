import Raw55OLFSubparents
import Raw55OLFExtraA
import Raw55OLFExtraB

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw55OLFUnion
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def selected (p : PartialMachine) : Bool :=
  BB6.Agent25Raw55OLF.selected p ||
  BB6.Agent25Raw55OLFExtraA.selected p ||
  BB6.Agent25Raw55OLFExtraB.selected p

theorem selected_sound (p : PartialMachine) (h : selected p = true)
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 7014 m := by
  simp only [selected, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact BB6.Agent25Raw55OLF.selected_sound p h m hm
  · exact BB6.Agent25Raw55OLFExtraA.selected_sound p h m hm
  · exact BB6.Agent25Raw55OLFExtraB.selected_sound p h m hm

def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)

theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = 10 := by decide
theorem remaining_count : remaining.length = 261 := by decide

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
end BB6.Agent25Raw55OLFUnion
