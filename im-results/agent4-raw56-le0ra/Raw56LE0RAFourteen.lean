import Raw56LE0RAPartialAll
import Raw56LE0RAM8552

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31FourHoleRoster BB6.Agent1Raw56.LE0RAPartial

def remaining14 := remaining15.filter (fun e => !sameTable e.2 M8552.table)

theorem count14 : remaining14.length = 14 := by decide

theorem leaf8552_cover (m : Machine) (hm : TNFQuotientCompatible M8552.table m) : WeightedBound 7014 m :=
  quotientSafe (by decide) (fun m h => weighted_never 7014 m (M8552.never m h)) m hm

theorem sound14 (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 7014 m ∨ ∃ e ∈ remaining14, TNFQuotientCompatible e.2 m := by
  rcases sound15 m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · cases hc : sameTable e.2 M8552.table with
    | false =>
      exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hc]⟩,hq⟩
    | true =>
      exact Or.inl (leaf8552_cover m (sameTable_sound hc ▸ hq))

#print axioms count14
#print axioms leaf8552_cover
#print axioms sound14
end BB6.Agent4Raw56LE0RA
