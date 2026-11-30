import Agent46CanonicalCut
import Raw132LD1684
import Raw132LDLF7232Cover
import Raw132LDExactPair

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-- 1LF/1684: 1RB0LF1RC0RA0RD---0RE1RD1LD1LF1LA0LE -/
theorem cover_1684 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,20,11,1,13,24,17,15,14,22,2,16]) :=
  BB6Coverage.Agent34Raw132LD1684.cover B
#print axioms cover_1684

/-- 1LF/7232: 1RB1RF1RC---0RD0LC0RE1RA1LD1LF1LC1RD -/
theorem cover_7232 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,23,11,24,13,8,17,3,14,22,10,15]) :=
  BB6.Agent31Raw132LDLF7232Cover.cover B
#print axioms cover_7232

/-- 1LF/14341: 1RB0LA1RC---0RD0RA0RE1RC1LD1LF1LF0LA -/
theorem cover_14341 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,1,17,11,14,22,22,0]) :=
  BB6.Agent2Raw132LDExactPair.cover14341 B
#print axioms cover_14341

end BB6.Agent2Raw132LDLiteralBank
