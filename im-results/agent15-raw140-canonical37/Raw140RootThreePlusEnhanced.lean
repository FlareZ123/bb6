import Raw140RootPlus
import Raw140RootThreeEnhanced

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Combine the 153 source-audited one- and two-hole Raw140 root cylinders with the
93 source-audited three-hole cylinders. The two exact table rosters are
checked against the post-plus 661-leaf roster; no count arithmetic or raw
index is used to infer membership. This leaves 568 conditional obligations
for the authentic nine-hole root at WeightedBound 10000.
-/
namespace BB6.Agent15Raw140ThreePlusEnhanced

open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

abbrev root := BB6.Agent10Raw140.parent
abbrev prior := BB6.Agent10Raw140.afterPlus

def matchesThreePlus (p : PartialMachine) : Bool :=
  BB6.Agent15Raw140ThreeRootCut.matchesThree p ||
    BB6.Agent15Raw140ThreeEnhancedCut.matchesThree p

def remaining := prior.filter fun e => !matchesThreePlus e.2

theorem exact_members :
    ((BB6.Agent15Raw140ThreeRoot.closed.map (fun c => c.table)) ++
      (BB6.Agent15Raw140ThreeRootEnhanced.closed.map (fun c => c.table))).all
      (fun p => prior.any (fun e => tableOK e.2 p)) = true := by decide +kernel

theorem remaining_count : remaining.length = 568 := by decide +kernel

theorem prior_root_entries :
    prior.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he' : e ∈ BB6.Agent10Raw140.before := (List.mem_filter.mp he).1
  exact List.all_eq_true.mp BB6.Agent10Raw140.plus_root_entries e he'

theorem matches_sound (p : PartialMachine) (h : matchesThreePlus p = true) :
    Cover (WeightedBound 10000) p := by
  by_cases h0 : BB6.Agent15Raw140ThreeRootCut.matchesThree p = true
  · exact BB6.Agent15Raw140ThreeRoot.matches_sound p h0
  · have h1 : BB6.Agent15Raw140ThreeEnhancedCut.matchesThree p = true := by
      simp [matchesThreePlus, h0] at h
      exact h
    exact BB6.Agent15Raw140ThreeRootEnhanced.matches_sound p h1

theorem sound (m : Machine) (hm : TNFQuotientCompatible root m) :
    WeightedBound 10000 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent10Raw140.plus_sound m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hs : matchesThreePlus e.2 = true
    · have hf := of_decide_eq_true (List.all_eq_true.mp prior_root_entries e he)
      have hc := matches_sound e.2 hs
      exact Or.inl (quotientSafe hf hc.sound m hq)
    · exact Or.inr ⟨e, by simp [remaining,he,hs], hq⟩

theorem cover_at_bound {B : Nat} (hB : 10000 ≤ B)
    (hRest : ∀ e ∈ remaining, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) root := by
  apply Cover.leaf
  intro m hm
  rcases sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · have he' : e ∈ prior := (List.mem_filter.mp he).1
    have hf := of_decide_eq_true (List.all_eq_true.mp prior_root_entries e he')
    exact quotientSafe hf (hRest e he).sound m hq

#print axioms exact_members
#print axioms remaining_count
#print axioms prior_root_entries
#print axioms matches_sound
#print axioms sound
#print axioms cover_at_bound

end BB6.Agent15Raw140ThreePlusEnhanced
