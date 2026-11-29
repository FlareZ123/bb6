import Raw56E1LESevenFull
import Raw56LE1LBFull

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.E1LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE

/-- The next exact E0 sibling is 1LB, inside the seven-member frontier
    remaining after the source-checked 1LF/17557 closure. -/
def oneLB : PartialMachine := refine p (4,false) (some ⟨true,false,1⟩)
def remaining6 := remaining7.filter (fun e => !sameTable e.2 oneLB)

theorem count6 : remaining6.length = 6 := by decide

theorem eq1LB : BB6.Agent11Raw56.LE1LB.p = oneLB :=
  sameTable_sound (by decide)

/-- Consume the complete 1LB child Cover, retaining every other residual
    child of the E1=0LE conditional frontier. -/
theorem sound6_closed : ∀ m, TNFQuotientCompatible p m →
    WeightedBound 40000 m ∨ ∃ e ∈ remaining6, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound7_closed m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hmatch : sameTable e.2 oneLB = true
    · have heq : e.2 = oneLB := sameTable_sound hmatch
      have hq1 : TNFQuotientCompatible BB6.Agent11Raw56.LE1LB.p m := by
        rw [eq1LB]
        exact heq ▸ hq
      have hb := BB6.Agent11Raw56.LE1LB.all_quotient m hq1
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hmatch]⟩,hq⟩

#print axioms count6
#print axioms eq1LB
#print axioms BB6.Agent11Raw56.LE1LB.all_quotient
#print axioms BB6.Agent11Raw56.LE1LB.cover
#print axioms sound6_closed
end BB6.Agent11Raw56.E1LE
