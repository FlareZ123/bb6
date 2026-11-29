import Raw56LE1RFPartialFrontier
import Raw56LE23919
import Raw56LE24475
import FourHoleResidualRoster

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE1RFComplete
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31FourHoleRoster BB6.Agent4Raw56.LE1RFPartial

abbrev q19 := BB6.Agent4Raw56.LE23919.p
abbrev q75 := BB6.Agent4Raw56.LE24475.table

theorem residuals_covered :
    remaining.all (fun e => sameTable e.2 q19 || sameTable e.2 q75) = true := by decide

theorem complete
    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 1000000 m := by
  rcases sound m hm with hb | ⟨e,he,hq⟩
  · exact hb
  · have h := List.all_eq_true.mp residuals_covered e he
    by_cases h19 : sameTable e.2 q19 = true
    · exact quotientSafe (p:=q19) (B:=1000000) (by decide)
        (fun m' hm' => weighted_never 1000000 m' (BB6.Agent4Raw56.LE23919.never m' hm'))
        m (sameTable_sound h19 ▸ hq)
    · have h75 : sameTable e.2 q75 = true := by simpa [h19] using h
      exact quotientSafe (p:=q75) (B:=1000000) (by decide)
        (fun m' hm' => weighted_never 1000000 m' (BB6.Agent4Raw56.LE24475.never m' hm'))
        m (sameTable_sound h75 ▸ hq)

theorem cover : Cover (WeightedBound 1000000) p :=
  Cover.leaf _ (fun m hm => complete m (compatible_quotient hm))
#print axioms residuals_covered
#print axioms complete
#print axioms cover
end BB6.Agent4Raw56.LE1RFComplete
