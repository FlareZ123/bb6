import Agent10Raw133Join6V20Two
import F17PushdownCover

namespace BB6.Agent30Raw133Join6Closed
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent31ThreeHole
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

theorem exact0 : tableOK Agent10Raw133F17Two.r0 Agent30F17PushdownR0.table = true := by decide +kernel
theorem exact5 : tableOK Agent10Raw133F17Two.r5 Agent30F17PushdownR5.table = true := by decide +kernel

theorem remaining_cover : ∀ t ∈ Agent10Raw133F17Two.remaining, Cover (WeightedBound 1000000) t := by
  intro t ht
  simp only [Agent10Raw133F17Two.remaining,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h <;> subst t
  · rw [tableOK_sound _ _ exact0]
    exact Agent30F17Pushdown.cover0 _
  · rw [tableOK_sound _ _ exact5]
    exact Agent30F17Pushdown.cover5 _

theorem f17_cover : Cover (WeightedBound 1000000) Agent10Raw133F17.parent :=
  Agent10Raw133F17Two.cover_of_remaining remaining_cover

/-- All 25^6 labelled completions of the exact six-hole E0=0LA cylinder. -/
theorem six_hole_cover : Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent :=
  Agent10Raw133Join6V20Two.six_hole_cover_of_remaining remaining_cover

#print axioms exact0
#print axioms exact5
#print axioms remaining_cover
#print axioms f17_cover
#print axioms six_hole_cover
end BB6.Agent30Raw133Join6Closed
