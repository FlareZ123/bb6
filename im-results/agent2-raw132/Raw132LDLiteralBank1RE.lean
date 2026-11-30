import Agent46CanonicalCut
import Raw132LD758
import Raw132LD1759Growth
import Raw132LD13256

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 1RE/758: 1RB1RF1RC0LD0RD1RF0RE0LA1LD1RE1LB--- -/
theorem cover_758 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,23,11,12,13,23,17,0,14,19,6,24]) :=
  BB6Coverage.Agent34Raw132LD758.cover B
#print axioms cover_758

/-- 1RE/1759: 1RB0LD1RC1RC0RD1RF0RE1LA1LD1RE0LA--- -/
theorem cover_1759 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,12,11,11,13,23,17,2,14,19,0,24]) :=
  BB6.Agent10Raw132LD1759Growth.cover B
#print axioms cover_1759

/-- 1RE/13256: 1RB0LF1RC0RA0RD---0RE1LF1LD1RE0LD0RB -/
theorem cover_13256 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,20,11,1,13,24,17,22,14,19,12,5]) :=
  BB6Coverage.Agent34Raw132LD13256.cover B
#print axioms cover_13256

end BB6.Agent2Raw132LDLiteralBank
