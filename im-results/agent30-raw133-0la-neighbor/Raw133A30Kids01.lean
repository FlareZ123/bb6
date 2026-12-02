import Raw133A30NeighborBase
import Raw133A30Far02

namespace BB6.Agent30Raw133Neighbor
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def kid04 : Cut := .split 18 (4,true) (byCutMove [
.closed (.cycle 16 28 false (4)),
.closed (.last 65 (3,true)),
.closed (.last 135 (3,true)),
.closed (.last 19 (3,true)),
.closed (.cycle 14 23 false (6)),
.closed (.last 75 (3,true)),
.closed (.last 22 (3,true)),
.closed (.last 532 (3,true)),
.closed (.cycle 10 15 true (2)),
.closed (.last 44 (3,true)),
.closed (.last 65 (3,true)),
.closed (.cycle 16 30 false (4)),
.closed (.last 42 (3,true)),
.closed (.last 79 (3,true)),
.closed (.last 24 (3,true)),
.closed (.last 19 (3,true)),
.closed (.last 36 (3,true)),
.closed (.last 92 (3,true)),
.closed (.last 22 (3,true)),
.closed (.last 61 (3,true)),
.bounded table034 1000 safe034,
.closed (.last 21 (3,true)),
.closed (.last 79 (3,true)),
.closed (.cycle 17 2 false (3))
])
theorem checked04 : check 1000 (child ⟨false,false,4⟩) 6 kid04 = true := by decide +kernel
#print axioms checked04

def kid05 : Cut := .closed (.cycle 22 1 false (-2))
theorem checked05 : check 1000 (child ⟨false,false,5⟩) 6 kid05 = true := by decide +kernel
#print axioms checked05

def kid06 : Cut := .closed (.cycle 9 9 true (1))
theorem checked06 : check 1000 (child ⟨false,true,0⟩) 6 kid06 = true := by decide +kernel
#print axioms checked06

def kid07 : Cut := .split 20 (3,true) (byCutMove [
.closed (.cycle 29 14 true (3)),
.closed (.cycle 7 20 true (-1)),
.closed (.cycle 14 8 false (6)),
.closed (.last 22 (4,true)),
.closed (.cycle 14 12 false (6)),
.closed (.cycle 17 10 true (3)),
.closed (.cycle 7 21 true (-1)),
.closed (.cycle 17 9 true (3)),
.closed (.cycle 9 15 true (1)),
.closed (.cycle 9 14 true (1)),
.closed (.cycle 7 22 true (-1)),
.closed (.cycle 17 10 true (3)),
.closed (.cycle 33 20 true (3)),
.closed (.cycle 10 11 true (2)),
.closed (.cycle 19 2 true (5)),
.closed (.last 22 (4,true)),
.closed (.cycle 17 6 true (3)),
.closed (.cycle 18 16 true (4)),
.closed (.cycle 18 14 true (4)),
.closed (.cycle 7 20 true (-1)),
.closed (.cycle 17 8 true (3)),
.closed (.last 22 (4,true)),
.closed (.cycle 17 12 true (3)),
.closed (.cycle 17 10 true (3))
])
theorem checked07 : check 1000 (child ⟨false,true,1⟩) 6 kid07 = true := by decide +kernel
#print axioms checked07
end BB6.Agent30Raw133Neighbor
