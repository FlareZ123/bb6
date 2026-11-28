import Raw56E1LESixClosed
import Raw56LE1LFFull

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.E1LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE

def oneLF : PartialMachine := refine p (4,false) (some ⟨true,false,5⟩)
def remaining7 := remaining8.filter (fun e => !sameTable e.2 oneLF)
theorem count7 : remaining7.length = 7 := by decide

theorem eq1LFPartial : BB6.Agent1Raw56.LE1LFPartial.p = oneLF :=
  sameTable_sound (by decide)

/-- Seventh complete E0 child. The 17557 residual has been consumed, not
    merely moved from the E0-child list to another unresolved leaf list. -/
theorem sound7_closed : ∀ m, TNFQuotientCompatible p m →
    WeightedBound 40000 m ∨ ∃ e ∈ remaining7, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound8_closed m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hmatch : sameTable e.2 oneLF = true
    · have heq : e.2 = oneLF := sameTable_sound hmatch
      have hq1 : TNFQuotientCompatible BB6.Agent1Raw56.LE1LFPartial.p m := by
        rw [eq1LFPartial]
        exact heq ▸ hq
      have hb := LE1LFFull.all_quotient m hq1
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hmatch]⟩,hq⟩

#print axioms count7
#print axioms eq1LFPartial
#print axioms sound7_closed
end BB6.Agent11Raw56.E1LE
