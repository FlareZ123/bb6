import Raw36ParentLive5AfterD110
import Raw36ParentLive3AfterD112D122

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Compose the source-accepted D110 parent Cover with the source-checked
D112+D122 three-live Raw36 interface. Once both imported producer closures
are authenticated and rebuilt in one Lean environment, this module should
leave only the three direct D1 Covers 0LA, 0LE and 1LE. This is an
intermediate consumer candidate until its source-closure workflow passes.
-/

namespace BB6.Agent29Raw36D110D112D122
open BB6Coverage BB6.Agent13BlankDelay

theorem d110_cover_at_5000 :
    Cover (WeightedBound 5000)
      (BB6.Agent29Raw36.d1Child ⟨false,true,4⟩) :=
  BB6.Agent29Raw36D110Parent.d110_cover_at 5000 (by decide)

/-- The D110 source-accepted parent Cover discharges the final explicit
premise of the D112+D122 three-live interface. -/
theorem parent_cover_from_three_direct :
    (∀ p ∈ BB6.Agent29Raw36D112D122.parentLiveAfterD112D122,
      Cover (WeightedBound 6766859) p) →
    Cover (WeightedBound 6766859) BB6.Agent29Raw36.parent :=
  BB6.Agent29Raw36D112D122.parent_cover_from_three_direct_and_full_d110_d122
    d110_cover_at_5000

theorem direct_live_count :
    BB6.Agent29Raw36D112D122.parentLiveAfterD112D122.length = 3 := by decide

#print axioms d110_cover_at_5000
#print axioms parent_cover_from_three_direct
#print axioms direct_live_count
end BB6.Agent29Raw36D110D112D122
