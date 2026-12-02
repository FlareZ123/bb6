import Raw133A30NeighborBase
import Raw133A30Far02
import Raw133A30Far03

namespace BB6.Agent30Raw133Neighbor
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def kid08 : Cut := .split 35 (3,true) (byCutMove [
.closed (.cycle 21 24 true (3)),
.bounded table035 1000 safe035,
.closed (.cycle 17 32 true (3)),
.bounded table036 1000 safe036,
.bounded table037 1000 safe037,
.closed (.cycle 10 33 true (2)),
.closed (.cycle 9 27 true (1)),
.closed (.cycle 17 27 true (3)),
.closed (.cycle 21 18 true (3)),
.closed (.cycle 10 31 true (2)),
.closed (.cycle 7 42 true (-1)),
.closed (.cycle 9 34 true (1)),
.closed (.cycle 7 29 true (-1)),
.closed (.cycle 10 31 true (2)),
.closed (.cycle 34 2 true (6)),
.bounded table038 1000 safe038,
.closed (.cycle 17 28 true (3)),
.closed (.cycle 11 31 true (3)),
.closed (.cycle 9 27 true (1)),
.closed (.cycle 7 38 true (-1)),
.closed (.cycle 7 60 true (-1)),
.closed (.last 37 (4,true)),
.closed (.cycle 10 35 true (2)),
.closed (.cycle 9 34 true (1))
])
theorem checked08 : check 1000 (child ⟨false,true,2⟩) 6 kid08 = true := by decide +kernel
#print axioms checked08

def kid09 : Cut := .bounded table039 1000 safe039
theorem checked09 : check 1000 (child ⟨false,true,3⟩) 6 kid09 = true := by decide +kernel
#print axioms checked09

def kid10 : Cut := .split 22 (3,true) (byCutMove [
.bounded table040 1000 safe040,
.bounded table041 1000 safe041,
.bounded table042 1000 safe042,
.closed (.last 24 (4,true)),
.bounded table043 1000 safe043,
.bounded table044 1000 safe044,
.closed (.cycle 7 23 true (-1)),
.closed (.cycle 17 11 true (3)),
.closed (.cycle 9 17 true (1)),
.closed (.cycle 9 16 true (1)),
.closed (.cycle 7 24 true (-1)),
.closed (.cycle 7 25 true (-1)),
.bounded table045 1000 safe045,
.closed (.cycle 10 13 true (2)),
.closed (.cycle 21 2 true (5)),
.closed (.last 24 (4,true)),
.bounded table046 1000 safe046,
.closed (.last 24 (4,true)),
.closed (.cycle 20 16 true (4)),
.closed (.cycle 7 22 true (-1)),
.closed (.cycle 17 10 true (3)),
.closed (.last 24 (4,true)),
.bounded table047 1000 safe047,
.closed (.cycle 20 18 true (4))
])
theorem checked10 : check 1000 (child ⟨false,true,4⟩) 6 kid10 = true := by decide +kernel
#print axioms checked10

def kid11 : Cut := .closed (.cycle 7 27 true (-1))
theorem checked11 : check 1000 (child ⟨false,true,5⟩) 6 kid11 = true := by decide +kernel
#print axioms checked11
end BB6.Agent30Raw133Neighbor
