import Raw56E1LEAfter1RF
import Raw56LE0LAFull

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent4Raw56.E1LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE BB6.Agent11Raw56.E1LE

theorem eq0LA_full : BB6.Agent4Raw56.LE0LA.p = one0LA :=
  sameTable_sound (by decide)

/-- Consume the complete 0LA branch at its exact accepted bound. -/
theorem sound1_closed (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 9000000000 m ∨ TNFQuotientCompatible one1RC m := by
  rcases sound2_closed m hm with hb | ⟨q,hq,hc⟩
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · simp only [remaining2,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with h | h
    · exact Or.inl (BB6.Agent4Raw56.LE0LA.all_quotient m (eq0LA_full.symm ▸ (h ▸ hc)))
    · exact Or.inr (h ▸ hc)

/-- One exact branch remains; a suitable 1RC Cover suffices for all E1=0LE. -/
theorem cover_of_one
    (hRC : ∀ m, TNFQuotientCompatible one1RC m → WeightedBound 9000000000 m) :
    Cover (WeightedBound 9000000000) p := by
  apply Cover.leaf
  intro m hm
  rcases sound1_closed m (compatible_quotient hm) with hb | hc
  · exact hb
  · exact hRC m hc

#print axioms eq0LA_full
#print axioms sound1_closed
#print axioms cover_of_one
end BB6.Agent4Raw56.E1LE
