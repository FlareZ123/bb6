import Raw56E1LESixFull
import Raw56LE1RBFull

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.E1LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE

/-- The exact E0=1RB sibling of the E1=0LE parent. -/
def oneRB : PartialMachine := refine p (4,false) (some ⟨true,true,1⟩)
def remaining5 := remaining6.filter (fun e => !sameTable e.2 oneRB)

theorem count5 : remaining5.length = 5 := by decide

theorem eq1RB : BB6.Agent4Raw56.LE1RB.p = oneRB :=
  sameTable_sound (by decide)

/-- Consume the complete 1RB child Cover, leaving five exact E0 siblings. -/
theorem sound5_closed : ∀ m, TNFQuotientCompatible p m →
    WeightedBound 40000 m ∨ ∃ e ∈ remaining5, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases sound6_closed m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases hmatch : sameTable e.2 oneRB = true
    · have heq : e.2 = oneRB := sameTable_sound hmatch
      have hq1 : TNFQuotientCompatible BB6.Agent4Raw56.LE1RB.p m := by
        rw [eq1RB]
        exact heq ▸ hq
      have hb := BB6.Agent4Raw56.LE1RB.all_quotient m hq1
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hmatch]⟩,hq⟩

#print axioms count5
#print axioms eq1RB
#print axioms BB6.Agent4Raw56.LE1RB.all_quotient
#print axioms BB6.Agent4Raw56.LE1RB.cover
#print axioms sound5_closed
end BB6.Agent11Raw56.E1LE
