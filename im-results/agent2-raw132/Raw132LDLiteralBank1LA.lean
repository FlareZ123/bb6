import Agent46CanonicalCut
import Raw132LDLAResidualBank

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 1LA/2529: 1RB0LA1RC1LE0RD0RF0RE0LA1LD1LA---0RD -/
theorem cover_2529 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,18,13,21,17,0,14,2,24,13]) :=
  BB6.Agent2Raw132LDLAResidualBank.cover_2529 B
#print axioms cover_2529

/-- 1LA/2605: 1RB0LA1RC1LE0RD0RF0RE1RF1LD1LA---0RA -/
theorem cover_2605 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,18,13,21,17,23,14,2,24,1]) :=
  BB6.Agent2Raw132LDLAResidualBank.cover_2605 B
#print axioms cover_2605

/-- 1LA/2712: 1RB0LD1RC1LE0RD0RF0RE0LA1LD1LA---0RD -/
theorem cover_2712 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,12,11,18,13,21,17,0,14,2,24,13]) :=
  BB6.Agent2Raw132LDLAResidualBank.cover_2712 B
#print axioms cover_2712

end BB6.Agent2Raw132LDLiteralBank
