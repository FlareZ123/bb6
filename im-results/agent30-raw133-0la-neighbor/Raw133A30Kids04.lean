import Raw133A30NeighborBase
import Raw133A30Far05
import Raw133A30Far06

namespace BB6.Agent30Raw133Neighbor
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def kid16 : Cut := .split 18 (4,true) (byCutMove [
.closed (.last 31 (3,true)),
.closed (.cycle 7 13 true (-1)),
.closed (.last 24 (3,true)),
.closed (.last 19 (3,true)),
.closed (.last 37 (3,true)),
.bounded table064 1000 safe064,
.closed (.cycle 22 16 false (2)),
.closed (.cycle 8 11 true (0)),
.closed (.last 22 (3,true)),
.closed (.last 19 (3,true)),
.closed (.last 24 (3,true)),
.closed (.cycle 7 13 true (-1)),
.closed (.last 63 (3,true)),
.bounded table065 1000 safe065,
.closed (.last 28 (3,true)),
.closed (.last 19 (3,true)),
.closed (.last 131 (3,true)),
.closed (.last 44 (3,true)),
.closed (.last 47 (3,true)),
.closed (.cycle 8 11 true (0)),
.closed (.last 22 (3,true)),
.closed (.last 19 (3,true)),
.closed (.last 51 (3,true)),
.bounded table066 1000 safe066
])
theorem checked16 : check 1000 (child ⟨true,false,4⟩) 6 kid16 = true := by decide +kernel
#print axioms checked16

def kid17 : Cut := .closed (.cycle 22 1 false (-2))
theorem checked17 : check 1000 (child ⟨true,false,5⟩) 6 kid17 = true := by decide +kernel
#print axioms checked17

def kid18 : Cut := .closed (.cycle 9 9 true (1))
theorem checked18 : check 1000 (child ⟨true,true,0⟩) 6 kid18 = true := by decide +kernel
#print axioms checked18

def kid19 : Cut := .split 20 (3,true) (byCutMove [
.bounded table067 1000 safe067,
.bounded table068 1000 safe068,
.bounded table069 1000 safe069,
.closed (.last 22 (4,true)),
.bounded table070 1000 safe070,
.bounded table071 1000 safe071,
.closed (.cycle 7 21 true (-1)),
.closed (.cycle 17 9 true (3)),
.closed (.cycle 9 15 true (1)),
.closed (.cycle 9 14 true (1)),
.closed (.cycle 7 22 true (-1)),
.closed (.cycle 7 21 true (-1)),
.bounded table072 1000 safe072,
.closed (.cycle 10 11 true (2)),
.closed (.cycle 19 2 true (5)),
.closed (.last 22 (4,true)),
.bounded table073 1000 safe073,
.bounded table074 1000 safe074,
.closed (.cycle 18 14 true (4)),
.closed (.cycle 7 20 true (-1)),
.closed (.cycle 17 8 true (3)),
.closed (.last 22 (4,true)),
.bounded table075 1000 safe075,
.closed (.cycle 18 14 true (4))
])
theorem checked19 : check 1000 (child ⟨true,true,1⟩) 6 kid19 = true := by decide +kernel
#print axioms checked19
end BB6.Agent30Raw133Neighbor
