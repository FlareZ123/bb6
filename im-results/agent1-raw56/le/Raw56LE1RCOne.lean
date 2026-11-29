import Raw56LE1RCPartialFrontier
import Raw56LE23011Cover
import Raw56LE23125Bound
import FourHoleResidualRoster

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE1RCOne
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit
open BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent31FourHoleRoster

abbrev q23011 := BB6.Agent1Raw56.LE23011Cover.p
abbrev q23125 := BB6.Agent11Raw56.LE1RC23125.p
abbrev p := BB6.Agent11Raw56.LE1RCPartial.p

/-- After the source-accepted 22621/22924/22928/22935 leaf proofs,
    only the two exact late-cover leaves are removed here. -/
def remaining1 := BB6.Agent11Raw56.LE1RCPartial.remaining.filter
    (fun e => !(sameTable e.2 q23011 || sameTable e.2 q23125))

theorem count1 : remaining1.length = 1 := by decide

theorem sound1 (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 1000000 m ∨ ∃ e ∈ remaining1, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent11Raw56.LE1RCPartial.sound m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · by_cases h1 : sameTable e.2 q23011 = true
    · have hq' : TNFQuotientCompatible q23011 m := sameTable_sound h1 ▸ hq
      have hb := BB6.Agent1Raw56.LE23011Cover.all_quotient m hq'
      exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
    · by_cases h2 : sameTable e.2 q23125 = true
      · have hq' : TNFQuotientCompatible q23125 m := sameTable_sound h2 ▸ hq
        exact Or.inl (BB6.Agent11Raw56.LE1RC23125.all_quotient m hq')
      · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [h1,h2]⟩,hq⟩

#print axioms count1
#print axioms sound1
end BB6.Agent11Raw56.LE1RCOne
