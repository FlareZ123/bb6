import Raw140RootCut
import Raw140FinalFourCovers

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent15Raw140FinalFourRoot
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot
open BB6.Agent15Raw140FinalFour

abbrev root := BB6.Agent10Raw140.parent
abbrev before := BB6.Agent10Raw140.before
def matchesFinal (p : PartialMachine) : Bool := tableOK p R627.p || tableOK p R725.p
def remaining := before.filter fun e => !matchesFinal e.2

theorem exact_members :
    (before.any fun e => tableOK e.2 R627.p) = true ∧
    (before.any fun e => tableOK e.2 R725.p) = true := by decide +kernel

theorem remaining_count : remaining.length = 812 := by decide +kernel

theorem root_entries :
    before.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide

theorem matches_sound (p : PartialMachine) (h : matchesFinal p = true) :
    Cover (WeightedBound 9455594) p := by
  rcases Bool.or_eq_true.mp h with h | h
  · rw [tableOK_sound _ _ h]
    exact R627.cover
  · rw [tableOK_sound _ _ h]
    exact R725.cover

theorem sound (m : Machine) (hm : TNFQuotientCompatible root m) :
    WeightedBound 9455594 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent10Raw140.root_sound m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · by_cases hs : matchesFinal e.2 = true
    · have hf := of_decide_eq_true (List.all_eq_true.mp root_entries e he)
      exact Or.inl (quotientSafe hf (matches_sound e.2 hs).sound m hq)
    · exact Or.inr ⟨e, by simp [remaining,he,hs], hq⟩

theorem cover_at_bound {B : Nat} (hB : 9455594 ≤ B)
    (hRest : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) root := by
  apply Cover.leaf
  intro m hm
  rcases sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · have he' : e ∈ before := (List.mem_filter.mp he).1
    have hf := of_decide_eq_true (List.all_eq_true.mp root_entries e he')
    exact quotientSafe hf (hRest e he).sound m hq

#print axioms exact_members
#print axioms remaining_count
#print axioms sound
#print axioms cover_at_bound
end BB6.Agent15Raw140FinalFourRoot
