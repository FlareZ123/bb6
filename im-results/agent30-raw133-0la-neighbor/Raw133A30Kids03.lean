import Raw133A30NeighborBase
import Raw133A30Far04
import Raw133A30Far05

namespace BB6.Agent30Raw133Neighbor
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def kid12 : Cut := .bounded table048 1000 safe048
theorem checked12 : check 1000 (child ⟨true,false,0⟩) 6 kid12 = true := by decide +kernel
#print axioms checked12

def kid13 : Cut := .split 45 (3,true) (byCutMove [
.bounded table049 1000 safe049,
.bounded table050 1000 safe050,
.bounded table051 1000 safe051,
.closed (.last 47 (4,true)),
.bounded table052 1000 safe052,
.bounded table053 1000 safe053,
.closed (.cycle 171 47 true (3)),
.closed (.cycle 58 11 true (6)),
.closed (.cycle 40 60 true (0)),
.bounded table054 1000 safe054,
.closed (.last 46 (4,true)),
.closed (.cycle 94 18 true (8)),
.closed (.cycle 89 26 true (3)),
.closed (.cycle 316 352 true (0)),
.closed (.cycle 44 2 true (4)),
.closed (.last 47 (4,true)),
.bounded table055 1000 safe055,
.closed (.cycle 235 36 true (7)),
.closed (.cycle 77 20 true (5)),
.bounded table056 1000 safe056,
.bounded table057 1000 safe057,
.closed (.last 48 (4,true)),
.closed (.last 46 (4,true)),
.closed (.cycle 301 30 true (17))
])
theorem checked13 : check 1000 (child ⟨true,false,1⟩) 6 kid13 = true := by decide +kernel
#print axioms checked13

def kid14 : Cut := .closed (.cycle 8 11 true (0))
theorem checked14 : check 1000 (child ⟨true,false,2⟩) 6 kid14 = true := by decide +kernel
#print axioms checked14

def kid15 : Cut := .split 18 (3,true) (byCutMove [
.closed (.cycle 55 18 true (1)),
.closed (.cycle 7 13 true (-1)),
.bounded table058 1000 safe058,
.closed (.last 44 (4,true)),
.closed (.last 19 (4,true)),
.bounded table059 1000 safe059,
.closed (.last 98 (4,true)),
.closed (.cycle 8 11 true (0)),
.closed (.cycle 9 17 true (1)),
.closed (.cycle 10 15 true (2)),
.closed (.last 19 (4,true)),
.closed (.cycle 7 13 true (-1)),
.bounded table060 1000 safe060,
.bounded table061 1000 safe061,
.closed (.cycle 27 2 true (5)),
.closed (.last 77 (4,true)),
.closed (.last 19 (4,true)),
.bounded table062 1000 safe062,
.closed (.cycle 63 20 true (3)),
.closed (.cycle 8 11 true (0)),
.closed (.cycle 18 10 true (2)),
.closed (.last 21 (4,true)),
.closed (.last 19 (4,true)),
.bounded table063 1000 safe063
])
theorem checked15 : check 1000 (child ⟨true,false,3⟩) 6 kid15 = true := by decide +kernel
#print axioms checked15
end BB6.Agent30Raw133Neighbor
