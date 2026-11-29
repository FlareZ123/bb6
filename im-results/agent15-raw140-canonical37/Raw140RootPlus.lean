import Raw140RootCut
import Raw140PlusCovers

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent10Raw140
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot

def matchesPlus (p : PartialMachine) : Bool :=
  BB6.Agent10Raw140Plus.closed.any (fun c => tableOK p c.table)
def afterPlus := before.filter (fun e => !matchesPlus e.2)

theorem afterPlus_count : afterPlus.length = 661 := by decide +kernel
theorem plus_root_entries : before.all (fun e => decide (e.2 initialSlot = some (some ⟨true,true,1⟩))) = true := by decide

theorem plus_sound (m : Machine) (hm : TNFQuotientCompatible parent m) :
    WeightedBound 10000 m ∨ ∃ e ∈ afterPlus, TNFQuotientCompatible e.2 m := by
  rcases root_sound m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hs : matchesPlus e.2 = true
    · have hf := of_decide_eq_true (List.all_eq_true.mp plus_root_entries e he)
      have hc := BB6.Agent10Raw140Plus.matches_sound e.2 hs
      exact Or.inl (quotientSafe hf hc.sound m hq)
    · exact Or.inr ⟨e, by simp [afterPlus,he,hs], hq⟩

theorem cover_after_plus {B : Nat} (hB : 10000 ≤ B)
    (hRest : ∀ e ∈ afterPlus, Cover (WeightedBound B) e.2) :
    Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  rcases plus_sound m (compatible_quotient hm) with hb | ⟨e,he,hq⟩
  · intro k d hk hd; exact Nat.le_trans (hb k d hk hd) hB
  · have he' : e ∈ before := (List.mem_filter.mp he).1
    have hf := of_decide_eq_true (List.all_eq_true.mp plus_root_entries e he')
    exact quotientSafe hf (hRest e he).sound m hq

#print axioms afterPlus_count
#print axioms plus_root_entries
#print axioms plus_sound
#print axioms cover_after_plus
end BB6.Agent10Raw140
