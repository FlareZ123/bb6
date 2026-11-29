import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,1,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 12))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,30,31,57,58,59,60,61,62,63,64,65,66,67,68,69,95,96,122,148,149,175],
.leaf (.basic (.halt 13)),
.leaf (.basic (.side 0 15 false (4))),
.leaf (.basic (.side 0 21 true (0))),
.split (4,false) [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],
.leaf (.basic (.halt 22)),
.leaf (.basic (.side 27 22 false (3))),
.leaf (.basic (.side 4 21 true (-2))),
.leaf (.basic (.side 38 18 false (0))),
.leaf (.basic (.side 10 28 false (5))),
.leaf (.basic (.side 1 22 false (4))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,1,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 16 9 false (1))),
.leaf (.basic (.side 10 136 false (7))),
.leaf (.basic (.side 16 15 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,1,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 16 13 false (1))),
.leaf (.basic (.side 10 152 false (6))),
.leaf (.basic (.side 4 28 false (4))),
.leaf (.basic (.side 10 68 false (3))),
.leaf (.basic (.side 194 48 false (-10))),
.leaf (.basic (.side 16 11 false (1))),
.leaf (.basic (.side 0 26 false (4))),
.leaf (.basic (.side 0 28 true (-2))),
.leaf (.last (5,true) 89),
.leaf (.last (5,true) 27),
.leaf (.basic (.side 18 5 false (0))),
.leaf (.basic (.side 10 146 false (7))),
.leaf (.basic (.side 18 5 false (0))),
.leaf (.last (5,true) 38),
.leaf (.basic (.side 0 21 true (0))),
.split (4,false) [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 4 26 true (0))),
.leaf (.basic (.side 17 13 false (4))),
.leaf (.basic (.side 27 3 true (1))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 16 13 false (3))),
.leaf (.basic (.side 17 13 false (5))),
.leaf (.basic (.side 0 21 false (4))),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.basic (.side 4 25 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.basic (.side 4 34 true (0))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (5,true) 19),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 18 13 false (1))),
.leaf (.basic (.side 16 13 false (3))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 0 20 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 4 18 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,4096,256,128,256,8,512,4096,512,4096],[8,16,520,512,520,4096,8,16,520,512,4096,4096,4096],5136⟩),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 4 17 false (4))),
.leaf (.basic (.side 0 16 false (4))),
.split (4,false) [70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 23 3 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 4 24 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 27 false (4))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,4,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,4,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 152 61 false (5))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,3,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (5,true) 53),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 15 9 false (1))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 4 14 false (4))),
.split (4,false) [97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 13 2 true (1))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 4 26 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 23 false (4))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 4 17 false (4))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,512,256,128,256,8,512,512,512,4096],[1024,16,520,512,520,4096,1024,16,520,512,4096,4096,4096],4096⟩),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,512,256,128,256,8,512,512,512,4096],[1024,16,520,512,520,4096,1024,16,520,512,4096,4096,4096],4096⟩),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 17),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 18),
.split (5,true) [123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 false (4))),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.basic (.side 0 29 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 0 20 false (4))),
.leaf (.basic (.side 4 24 true (0))),
.leaf (.basic (.side 4 24 false (4))),
.leaf (.basic (.side 4 34 true (0))),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.basic (.side 0 28 false (4))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 4 22 false (4))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 0 16 false (4))),
.leaf (.basic (.side 4 26 true (0))),
.leaf (.basic (.side 0 24 false (4))),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.basic (.side 4 13 true (1))),
.split (5,true) [150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 13 2 true (0))),
.leaf (.basic (.side 20 8 false (1))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 4 18 false (4))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 4 23 false (4))),
.leaf (.basic (.side 0 21 false (4))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 21 29 false (3))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 21 8 false (1))),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 4 14 false (4))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 15 8 false (0))),
.leaf (.basic (.side 12 4 true (0))),
.leaf (.basic (.side 12 2 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,50],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 13 3 true (3))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 0 27 true (0))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.split (0,true) [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 4 14 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 6 12 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 0 29 true (0))),
.leaf (.basic (.side 6 12 true (2))),
.leaf (.last (5,true) 19),
.leaf (.basic (.side 15 3 true (4))),
.leaf (.last (5,true) 19),
.leaf (.last (5,true) 19),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 16 2 true (4))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,44,45,71,72,73,74,100],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 13 3 true (3))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 6 10 true (2))),
.split (5,true) [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],
.leaf (.basic (.halt 18)),
.leaf (.last (0,true) 19),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (0,true) 19),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 67 1 false (-1))),
.leaf (.basic (.side 1 18 true (1))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 1 18 true (1))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 2 17 true (2))),
.leaf (.basic (.side 19 15 false (3))),
.leaf (.basic (.side 2 17 true (2))),
.leaf (.basic (.side 21 16 false (3))),
.leaf (.basic (.side 3 16 true (2))),
.leaf (.basic (.side 32 15 false (3))),
.leaf (.basic (.side 31 13 false (3))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.basic (.side 23 1 false (1))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.basic (.side 16 31 false (5))),
.leaf (.basic (.side 18 23 false (5))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.last (0,true) 22),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 15 1 true (5))),
.split (5,true) [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70],
.leaf (.basic (.halt 18)),
.leaf (.last (0,true) 19),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.last (0,true) 19),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 46 1 false (0))),
.leaf (.basic (.side 8 11 true (2))),
.leaf (.basic (.side 8 15 true (1))),
.leaf (.basic (.side 8 11 true (2))),
.leaf (.basic (.side 10 41 true (0))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,30,30,1,64],[64,16,30,8,30,30,64],64⟩),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 21 16 false (3))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 10 17 true (1))),
.leaf (.basic (.side 10 15 true (1))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.basic (.side 23 1 false (1))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,26,18,1,64],[64,16,18,8,18,16,64],64⟩),
.leaf (.basic (.side 74 52 false (5))),
.leaf (.last (0,true) 20),
.leaf (.last (0,true) 22),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.split (0,true) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 23 false (5))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,32,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 14 4 true (4))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.last (5,true) 19),
.leaf (.basic (.side 15 3 true (4))),
.leaf (.last (5,true) 19),
.leaf (.last (5,true) 19),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,3,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,47,48,49,50],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 22 3 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 15 11 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 15 19 false (2))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 9 39 true (-1))),
.leaf (.basic (.side 20 11 true (2))),
.leaf (.basic (.side 9 35 true (-1))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 18 53 false (5))),
.leaf (.basic (.side 15 11 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,8,2,64],[64,6,2,6,32,64,64],64⟩),
.leaf (.basic (.side 9 31 true (-1))),
.leaf (.basic (.side 31 1 false (-1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 55 1 false (-3))),
.split (5,true) [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46],
.leaf (.basic (.halt 17)),
.leaf (.last (0,true) 18),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (0,true) 18),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 15 15 false (2))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.far 1 true ⟨0,[0,0],[2,2,2,4,32,2,64],[64,2,2,2,32,64,64],64⟩),
.split (5,true) [51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75],
.leaf (.basic (.halt 18)),
.leaf (.last (0,true) 19),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (0,true) 19),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,9,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 17 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,15,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 16 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,21,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 17 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,4,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 11 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,10,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,16,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 9 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,22,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,5,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,11,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C14
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C15
def codes : List Nat := [21,0,22,12,11,15,16,23,0,7,17,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 20 9 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C15
