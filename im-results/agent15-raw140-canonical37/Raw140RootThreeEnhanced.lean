import Raw140RootThreeLocal
import Raw140ThreeRootEnhancedCovers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Exact three-hole closed-cylinder cut of the authentic nine-hole Raw140 root.
The search is untrusted: the imported roster carries one kernel-checked Cover
for each exact partial table. All other root residuals are retained. -/
namespace BB6.Agent15Raw140ThreeEnhancedCut
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

abbrev root := BB6.Agent10Raw140.parent
abbrev before := BB6.Agent10Raw140.before
abbrev prior := BB6.Agent15Raw140ThreeRootCut.remaining

def matchesThree (p : PartialMachine) : Bool :=
  BB6.Agent15Raw140ThreeRootEnhanced.closed.any (fun c => tableOK p c.table)

def remaining := prior.filter fun e => !matchesThree e.2

theorem exact_members :
    BB6.Agent15Raw140ThreeRootEnhanced.closed.all
      (fun c => prior.any (fun e => tableOK e.2 c.table)) = true := by decide +kernel

theorem remaining_count : remaining.length = 721 := by decide +kernel

theorem root_entries :
    before.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide

theorem sound (m : Machine) (hm : TNFQuotientCompatible root m) :
    WeightedBound 10000 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent15Raw140ThreeRootCut.sound m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hs : matchesThree e.2 = true
    · have hf := of_decide_eq_true (List.all_eq_true.mp root_entries e (List.mem_filter.mp he).1)
      have hc := BB6.Agent15Raw140ThreeRootEnhanced.matches_sound e.2 hs
      exact Or.inl (quotientSafe hf hc.sound m hq)
    · exact Or.inr ⟨e, by simp [remaining,he,hs], hq⟩

theorem cover_at_bound {B : Nat} (hB : 10000 ≤ B)
    (hRest : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) root := by
  apply Cover.leaf
  intro m hm
  rcases sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · have he' : e ∈ before := (List.mem_filter.mp (List.mem_filter.mp he).1).1
    have hf := of_decide_eq_true (List.all_eq_true.mp root_entries e he')
    exact quotientSafe hf (hRest e he).sound m hq

#print axioms exact_members
#print axioms remaining_count
#print axioms sound
#print axioms cover_at_bound
end BB6.Agent15Raw140ThreeEnhancedCut
