import Agent46CanonicalCut
import Raw132RF805Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 0RF/805: 1RB0LE1RC---0RD1RE0RE1LF1LD0RF1LB0LA -/
theorem cover_805 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,16,11,24,13,19,17,22,14,21,6,0]) :=
  BB6.Agent2Raw132RF805Cover.cover_805 B
#print axioms cover_805

end BB6.Agent2Raw132LDLiteralBank
