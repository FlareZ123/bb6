import F126GapDrain
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace BB6.Agent26F126OddReset
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent26F126GapDrain

def one20 : List Bool := one10++one10

/-- Covers the recurrent odd-tip reset in the authentic orbit in one
    exact step, with no assumptions on the untouched tail. -/
theorem odd_reset (L : List Bool) :
    run0 p 151 (rightBlank (one3++zero4++zero4++L)) =
      some (rightBlank (one20++L)) := by rfl

#print axioms odd_reset
end BB6.Agent26F126OddReset
