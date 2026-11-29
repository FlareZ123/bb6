import Raw56LE1RCPartialFrontier
import Raw56LE22924
import Raw56LE22935
import Raw56LE22928
import FourHoleResidualRoster

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent11Raw56.LE1RCEight
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31ThreeHole BB6.Agent10ZipAudit BB6.Agent48PrefixAudit
open BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial BB6.Agent31FourHoleRoster

abbrev q24 := BB6.Agent11Raw56.LE22924.table
abbrev q28 := BB6.Agent11Raw56.LE22928.table
abbrev q35 := BB6.Agent11Raw56.LE22935.table
abbrev p := BB6.Agent11Raw56.LE1RCPartial.p

def remaining8 := BB6.Agent11Raw56.LE1RCPartial.remaining.filter
    (fun e => !(sameTable e.2 q24 || sameTable e.2 q35 || sameTable e.2 q28))

theorem count8 : remaining8.length = 8 := by decide

theorem safe24 (m : Machine) (hq : TNFQuotientCompatible q24 m) : WeightedBound 40000 m := by
  apply quotientSafe (p:=q24) (B:=40000) (by decide) ?_ m hq
  intro m' hm'
  exact weighted_never 40000 m' (BB6.Agent11Raw56.LE22924.never m' hm')

theorem safe35 (m : Machine) (hq : TNFQuotientCompatible q35 m) : WeightedBound 40000 m := by
  apply quotientSafe (p:=q35) (B:=40000) (by decide) ?_ m hq
  intro m' hm'
  exact weighted_never 40000 m' (BB6.Agent11Raw56.LE22935.never m' hm')

theorem safe28 (m : Machine) (hq : TNFQuotientCompatible q28 m) : WeightedBound 40000 m := by
  apply quotientSafe (p:=q28) (B:=40000) (by decide) ?_ m hq
  intro m' hm'
  exact weighted_never 40000 m' (BB6.Agent11Raw56.LE22928.never m' hm')

theorem sound8 (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 40000 m ∨ ∃ e ∈ remaining8, TNFQuotientCompatible e.2 m := by
  rcases BB6.Agent11Raw56.LE1RCPartial.sound m hm with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases h1 : sameTable e.2 q24 = true
    · exact Or.inl (safe24 m (sameTable_sound h1 ▸ hq))
    · by_cases h2 : sameTable e.2 q35 = true
      · exact Or.inl (safe35 m (sameTable_sound h2 ▸ hq))
      · by_cases h3 : sameTable e.2 q28 = true
        · exact Or.inl (safe28 m (sameTable_sound h3 ▸ hq))
        · exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [h1,h2,h3]⟩,hq⟩

#print axioms count8
#print axioms sound8
end BB6.Agent11Raw56.LE1RCEight
