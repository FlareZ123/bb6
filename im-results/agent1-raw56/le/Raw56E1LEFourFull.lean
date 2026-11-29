import Raw56E1LEFiveFull
import Raw56LE0RAComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.E1LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE

/-- The exact E0=0RA sibling of the E1=0LE parent. -/
def one0RA : PartialMachine := refine p (4,false) (some ⟨false,true,0⟩)
def remaining4 := remaining5.filter (fun e => !sameTable e.2 one0RA)

theorem count4 : remaining4.length = 4 := by decide

theorem eq0RA : BB6.Agent1Raw56.LE0RAPartial.p = one0RA :=
  sameTable_sound (by decide)

/-- Consume the complete 0RA child Cover, leaving four exact E0 siblings. -/
theorem sound4_closed : ∀ m, TNFQuotientCompatible p m →
    WeightedBound 40000 m ∨ ∃ e ∈ remaining4, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound5_closed m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hmatch : sameTable e.2 one0RA = true
    · have heq : e.2 = one0RA := sameTable_sound hmatch
      have hq0RA : TNFQuotientCompatible BB6.Agent1Raw56.LE0RAPartial.p m := by
        rw [eq0RA]
        exact heq ▸ hq
      have hb := BB6.Agent4Raw56LE0RA.complete m hq0RA
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hmatch]⟩,hq⟩

#print axioms count4
#print axioms eq0RA
#print axioms BB6.Agent4Raw56LE0RA.complete
#print axioms BB6.Agent4Raw56LE0RA.cover
#print axioms sound4_closed
end BB6.Agent11Raw56.E1LE
