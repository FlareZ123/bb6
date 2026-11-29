import Raw132LD0LE3542Cover
import Raw132LD13256
import Raw132LD1684
import Raw132LD1759Growth
import Raw132LD758
import Raw132LDExactPair
import Raw132LDHardCovers
import Raw132LDLAResidualBank
import Raw132LDLF7232Cover
import Raw132RF805Cover

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDLiteralBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut

/-! Every declaration is typed against the frozen literal roster, independently
    encoded from its transition string. This prevents aliases silently
    certifying a different table. -/

/-- 0LE/3542: 1RB1RD1RC1RA0RD---0RE0LF1LD0LE1LA0LA -/
theorem cover_3542 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,3,13,24,17,20,14,16,2,0]) :=
  BB6.Agent31Raw132LD0LE3542Cover.cover B
#print axioms cover_3542

/-- 0RF/805: 1RB0LE1RC---0RD1RE0RE1LF1LD0RF1LB0LA -/
theorem cover_805 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,16,11,24,13,19,17,22,14,21,6,0]) :=
  BB6.Agent2Raw132RF805Cover.cover_805 B
#print axioms cover_805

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

/-- 1LB/4929: 1RB1LE1RC0LB0RD1RF0RE---1LD1LB1LA1RC -/
theorem cover_4929 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,18,11,4,13,23,17,24,14,6,2,11]) :=
  BB6.Agent20Raw132LDHardCovers.cover_4929 B
#print axioms cover_4929

/-- 1LE/21: 1RB0LA1RC---0RD0RF0RE0LA1LD1LE---0RD -/
theorem cover_21 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,21,17,0,14,18,24,13]) :=
  BB6.Agent20Raw132LDHardCovers.cover_21 B
#print axioms cover_21

/-- 1LE/44: 1RB0LA1RC0RC0RD1RF0RE0LA1LD1LE---0LB -/
theorem cover_44 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,9,13,23,17,0,14,18,24,4]) :=
  BB6.Agent20Raw132LDHardCovers.cover_44 B
#print axioms cover_44

/-- 1LE/4516: 1RB1LF1RC1LA0RD---0RE1RA1LD1LE1RC0LF -/
theorem cover_4516 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,2,13,24,17,3,14,18,11,20]) :=
  BB6.Agent20Raw132LDHardCovers.cover_4516 B
#print axioms cover_4516

/-- 1LE/4517: 1RB1LF1RC0RD0RD---0RE1RA1LD1LE1RC0LF -/
theorem cover_4517 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,13,13,24,17,3,14,18,11,20]) :=
  BB6.Agent20Raw132LDHardCovers.cover_4517 B
#print axioms cover_4517

/-- 1LE/4518: 1RB1LF1RC0RF0RD---0RE1RA1LD1LE1RC0LF -/
theorem cover_4518 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,22,11,21,13,24,17,3,14,18,11,20]) :=
  BB6.Agent20Raw132LDHardCovers.cover_4518 B
#print axioms cover_4518

/-- 1LE/10147: 1RB0LA1RC---0RD0RA0RE0LF1LD1LE0RB0LA -/
theorem cover_10147 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,1,17,20,14,18,5,0]) :=
  BB6.Agent2Raw132LDExactPair.cover10147 B
#print axioms cover_10147

/-- 1LE/11861: 1RB0RD1RC---0RD0RA0RE0LF1LD1LE1RB0LF -/
theorem cover_11861 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,13,11,24,13,1,17,20,14,18,7,20]) :=
  BB6.Agent20Raw132LDHardCovers.cover_11861 B
#print axioms cover_11861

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

/-- 1RF/2009: 1RB0LA1RC1LA0RD1RD0RE---1LD1RF0LB1RA -/
theorem cover_2009 (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,2,13,15,17,24,14,23,4,3]) :=
  BB6.Agent20Raw132LDHardCovers.cover_2009 B
#print axioms cover_2009

end BB6.Agent2Raw132LDLiteralBank
