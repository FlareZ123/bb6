import Raw56Root13LB
import Raw56E1LEComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56Root12LBLE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster

def remaining12LBLE :=
  BB6.Agent1Raw56Root13LB.remaining13LB.filter
    (fun e => !sameTable e.2 BB6.Agent1Raw56E1LE.p)

theorem count12LBLE : remaining12LBLE.length = 12 := by decide

theorem sound12LBLE :
    ∀ m, TNFQuotientCompatible BB6.Agent1Raw56Root.parent m →
      WeightedBound 9000000000 m ∨
        ∃ e ∈ remaining12LBLE, TNFQuotientCompatible e.2 m := by
  intro m hm
  rcases BB6.Agent1Raw56Root13LB.sound13LB m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · by_cases hmatch : sameTable e.2 BB6.Agent1Raw56E1LE.p = true
    · have hEq : e.2 = BB6.Agent1Raw56E1LE.p := sameTable_sound hmatch
      exact Or.inl (BB6.Agent11Raw56.E1LEComplete.all_quotient m (hEq ▸ hq))
    · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hmatch]⟩,hq⟩

#print axioms count12LBLE
#print axioms sound12LBLE
end BB6.Agent11Raw56Root12LBLE
