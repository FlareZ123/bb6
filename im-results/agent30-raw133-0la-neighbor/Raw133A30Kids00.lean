import Raw133A30NeighborBase
import Raw133A30Far00
import Raw133A30Far01
import Raw133A30Far02

namespace BB6.Agent30Raw133Neighbor
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def kid00 : Cut := .split 75 (3,true) (byCutMove [
.bounded table000 1000 safe000,
.closed (.cycle 88 12 false (-2)),
.bounded table001 1000 safe001,
.closed (.last 77 (4,true)),
.bounded table002 1000 safe002,
.bounded table003 1000 safe003,
.bounded table004 1000 safe004,
.closed (.cycle 72 39 true (4)),
.closed (.cycle 70 24 true (2)),
.bounded table005 1000 safe005,
.bounded table006 1000 safe006,
.bounded table007 1000 safe007,
.bounded table008 1000 safe008,
.closed (.cycle 230 16 false (-2)),
.closed (.cycle 74 2 true (6)),
.closed (.last 77 (4,true)),
.bounded table009 1000 safe009,
.bounded table010 1000 safe010,
.bounded table011 1000 safe011,
.bounded table012 1000 safe012,
.bounded table013 1000 safe013,
.closed (.last 77 (4,true)),
.bounded table014 1000 safe014,
.bounded table015 1000 safe015
])
theorem checked00 : check 1000 (child ⟨false,false,0⟩) 6 kid00 = true := by decide +kernel
#print axioms checked00

def kid01 : Cut := .split 22 (3,true) (byCutMove [
.bounded table016 1000 safe016,
.closed (.cycle 33 6 false (-1)),
.bounded table017 1000 safe017,
.closed (.last 24 (4,true)),
.bounded table018 1000 safe018,
.bounded table019 1000 safe019,
.closed (.cycle 7 23 true (-1)),
.closed (.cycle 39 6 false (-1)),
.closed (.cycle 9 17 true (1)),
.closed (.cycle 9 16 true (1)),
.closed (.cycle 7 24 true (-1)),
.closed (.cycle 18 12 true (2)),
.bounded table020 1000 safe020,
.closed (.cycle 10 13 true (2)),
.closed (.cycle 21 2 true (5)),
.closed (.last 24 (4,true)),
.bounded table021 1000 safe021,
.bounded table022 1000 safe022,
.closed (.cycle 20 16 true (4)),
.closed (.cycle 7 22 true (-1)),
.closed (.cycle 18 10 true (2)),
.closed (.last 24 (4,true)),
.bounded table023 1000 safe023,
.closed (.cycle 20 18 true (4))
])
theorem checked01 : check 1000 (child ⟨false,false,1⟩) 6 kid01 = true := by decide +kernel
#print axioms checked01

def kid02 : Cut := .split 54 (3,true) (byCutMove [
.bounded table024 1000 safe024,
.bounded table025 1000 safe025,
.closed (.cycle 28 28 false (4)),
.closed (.last 56 (4,true)),
.closed (.cycle 29 26 false (3)),
.bounded table026 1000 safe026,
.closed (.cycle 28 30 false (4)),
.closed (.cycle 1281 388 true (25)),
.closed (.cycle 1202 20 true (26)),
.closed (.cycle 87 36 true (3)),
.closed (.last 55 (4,true)),
.closed (.cycle 825 3099 true (-1)),
.bounded table027 1000 safe027,
.closed (.cycle 710 84 true (26)),
.closed (.cycle 53 2 true (1)),
.closed (.last 56 (4,true)),
.closed (.cycle 29 26 false (3)),
.closed (.cycle 303 51 true (11)),
.bounded table028 1000 safe028,
.closed (.cycle 316 1109 true (16)),
.closed (.cycle 117 36 true (5)),
.closed (.last 60 (4,true)),
.closed (.last 55 (4,true)),
.bounded table029 1000 safe029
])
theorem checked02 : check 1000 (child ⟨false,false,2⟩) 6 kid02 = true := by decide +kernel
#print axioms checked02

def kid03 : Cut := .split 18 (3,true) (byCutMove [
.closed (.cycle 38 14 false (-2)),
.bounded table030 1000 safe030,
.closed (.cycle 22 19 false (4)),
.closed (.cycle 29 13 false (1)),
.closed (.last 19 (4,true)),
.bounded table031 1000 safe031,
.closed (.cycle 7 23 true (-1)),
.closed (.cycle 28 25 false (4)),
.closed (.cycle 10 15 true (2)),
.closed (.cycle 38 24 true (2)),
.closed (.last 46 (4,true)),
.closed (.last 21 (4,true)),
.closed (.cycle 78 24 true (4)),
.closed (.cycle 132 234 true (0)),
.closed (.cycle 23 2 true (5)),
.closed (.last 51 (4,true)),
.closed (.last 19 (4,true)),
.closed (.cycle 28 19 false (0)),
.closed (.cycle 20 16 true (4)),
.closed (.cycle 37 105 true (1)),
.bounded table032 1000 safe032,
.closed (.last 20 (4,true)),
.bounded table033 1000 safe033,
.closed (.cycle 17 2 false (3))
])
theorem checked03 : check 1000 (child ⟨false,false,3⟩) 6 kid03 = true := by decide +kernel
#print axioms checked03
end BB6.Agent30Raw133Neighbor
