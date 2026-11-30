import Agent46CanonicalCut
import Raw132LD0LE3542Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 0LE/3542: 1RB1RD1RC1RA0RD---0RE0LF1LD0LE1LA0LA -/
theorem cover_3542 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,3,13,24,17,20,14,16,2,0]) :=
  BB6.Agent31Raw132LD0LE3542Cover.cover B
#print axioms cover_3542

end BB6.Agent2Raw132LDLiteralBank
