import Raw54RootOneRFCycle0RD
import Raw54RootOneRFCycle0RF
import ZeroLAPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent43.Raw54RootOneRF.Raw54RootOneRFHardTwo
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent43.Raw54ZeroLA

def table : PartialMachine := FAR.fromCodes [7, 10, 11, 24, 13, 17, 14, 16, 0, 23, 9, 24]
def tree : Cut := .split 591 (5,true) (byCutMove [
.closed (.cycle 751 122 true (11)),
.closed (.last 592 (1,true)),
.closed (.cycle 1124 483 true (16)),
.closed (.cycle 741 116 true (11)),
.closed (.cycle 834 363 true (4)),
.closed (.cycle 1196 346 false (4)),
.closed (.cycle 3211 255 true (43)),
.closed (.last 592 (1,true)),
.closed (.cycle 830 357 true (4)),
.bounded BB6.Agent43.Raw54RootOneRF.Raw54RootOneRFCycle0RD.table 100000 (fun m hm => weighted_never 100000 m (BB6.Agent43.Raw54RootOneRF.Raw54RootOneRFCycle0RD.never m hm)),
.closed (.cycle 1722 346 false (4)),
.bounded BB6.Agent43.Raw54RootOneRF.Raw54RootOneRFCycle0RF.table 100000 (fun m hm => weighted_never 100000 m (BB6.Agent43.Raw54RootOneRF.Raw54RootOneRFCycle0RF.never m hm)),
.closed (.cycle 852 346 false (8)),
.closed (.last 592 (1,true)),
.closed (.cycle 598 54 true (8)),
.closed (.cycle 850 346 false (8)),
.closed (.cycle 590 2 true (6)),
.closed (.cycle 603 56 true (7)),
.closed (.last 597 (1,true)),
.closed (.last 592 (1,true)),
.closed (.cycle 1104 467 true (16)),
.closed (.cycle 1423 98 true (31)),
.closed (.cycle 596 56 true (8)),
.closed (.cycle 594 11 true (10))
])
theorem checked : check 100000 table 6 tree = true := (prefixCheck_eq _ _ _ _).symm.trans (by decide)
theorem bound (m : Machine) (hm : compatible table m) : WeightedBound 100000 m :=
  complete 100000 table tree (by decide) (codes_nohalt _) checked (by decide) m hm
theorem cover : Cover (WeightedBound 100000) table := Cover.leaf table bound
#print axioms bound
#print axioms cover
end BB6.Agent43.Raw54RootOneRF.Raw54RootOneRFHardTwo
