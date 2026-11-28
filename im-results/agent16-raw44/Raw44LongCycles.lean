import Raw44RemainingFAR
import PackedZipAudit
import ZipThreeHoleAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent16Raw44LongCycles
open BB6Coverage BB6Coverage.Agent10ZipAudit BB6Coverage.FAR BB6.Agent16Raw44RemainingFAR
namespace B10RB124
-- 1RB---_1RC0RB_0RD1RE_1LD1LB_1RA1LF_1LC0LF
def table : PartialMachine := fromCodes [7,24,11,5,13,19,14,6,3,22,10,20]
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  zipCycle_sound table 280 209 true (6) (by decide) (by decide +kernel) m hm
#print axioms never
end B10RB124
namespace B11LC128
-- 1RB0LB_1RC1LC_0RD1RE_1LD1LB_0RF1LA_---0RD
def table : PartialMachine := fromCodes [7,4,11,10,13,19,14,6,21,2,24,13]
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  zipCycle_sound table 362 170 false (-2) (by decide) (by decide +kernel) m hm
#print axioms never
end B11LC128
end BB6.Agent16Raw44LongCycles
