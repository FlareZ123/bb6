import Raw133A30NeighborBase
import Raw133A30Far06
import Raw133A30Far07

namespace BB6.Agent30Raw133Neighbor
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def kid20 : Cut := .split 28 (3,true) (byCutMove [
.closed (.cycle 19 17 false (5)),
.bounded table076 1000 safe076,
.closed (.cycle 30 5 false (0)),
.closed (.last 30 (4,true)),
.closed (.cycle 29 5 false (-1)),
.bounded table077 1000 safe077,
.closed (.cycle 31 33 true (3)),
.closed (.cycle 29 232 true (1)),
.closed (.cycle 27 58 true (-1)),
.closed (.cycle 34 35 true (2)),
.closed (.last 36 (4,true)),
.closed (.cycle 178 170 true (0)),
.bounded table078 1000 safe078,
.closed (.cycle 31 41 true (1)),
.closed (.cycle 27 2 true (-1)),
.closed (.last 30 (4,true)),
.closed (.cycle 29 5 false (-1)),
.closed (.cycle 32 41 true (2)),
.closed (.cycle 29 35 true (1)),
.closed (.cycle 29 97 true (1)),
.closed (.cycle 72 43 true (0)),
.closed (.last 30 (4,true)),
.bounded table079 1000 safe079,
.closed (.cycle 30 42 true (2))
])
theorem checked20 : check 1000 (child ⟨true,true,2⟩) 6 kid20 = true := by decide +kernel
#print axioms checked20

def kid21 : Cut := .split 19 (4,true) (byCutMove [
.bounded table080 1000 safe080,
.bounded table081 1000 safe081,
.closed (.cycle 10 13 true (2)),
.closed (.last 20 (3,true)),
.closed (.cycle 14 25 false (6)),
.closed (.cycle 25 3 false (-1)),
.closed (.cycle 16 4 false (4)),
.closed (.last 46 (3,true)),
.closed (.cycle 10 11 true (2)),
.closed (.last 20 (3,true)),
.closed (.cycle 9 13 true (1)),
.bounded table082 1000 safe082,
.closed (.cycle 34 8 false (0)),
.closed (.last 120 (3,true)),
.closed (.cycle 7 17 true (-1)),
.closed (.last 20 (3,true)),
.unresolved,
.closed (.last 28 (3,true)),
.bounded table083 1000 safe083,
.bounded table084 1000 safe084,
.closed (.cycle 10 11 true (2)),
.closed (.last 20 (3,true)),
.bounded table085 1000 safe085,
.closed (.cycle 24 5 false (0))
])
theorem checked21 : check 1000 (child ⟨true,true,3⟩) 6 kid21 = true := by decide +kernel
#print axioms checked21

def kid22 : Cut := .closed (.cycle 23 3 false (-1))
theorem checked22 : check 1000 (child ⟨true,true,4⟩) 6 kid22 = true := by decide +kernel
#print axioms checked22

def kid23 : Cut := .bounded table086 1000 safe086
theorem checked23 : check 1000 (child ⟨true,true,5⟩) 6 kid23 = true := by decide +kernel
#print axioms checked23
end BB6.Agent30Raw133Neighbor
