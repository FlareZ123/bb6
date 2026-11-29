import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C0
def codes : List Nat := [21,18,22,8,11,15,16,23,1,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 12))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C1
def codes : List Nat := [21,18,22,8,11,15,16,23,2,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
.leaf (.basic (.halt 14)),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.split (5,false) [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 4 14 false (4))),
.leaf (.basic (.side 22 8 false (2))),
.leaf (.basic (.side 26 8 false (0))),
.leaf (.last (5,true) 59),
.leaf (.basic (.side 8 20 false (3))),
.leaf (.basic (.side 19 8 false (1))),
.leaf (.basic (.side 19 8 false (-1))),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 25 8 false (-1))),
.leaf (.basic (.side 23 8 false (1))),
.leaf (.basic (.side 23 8 false (-1))),
.leaf (.basic (.side 20 8 false (1))),
.leaf (.basic (.side 24 8 false (-2))),
.leaf (.basic (.side 23 8 false (1))),
.leaf (.basic (.side 23 8 false (-1))),
.leaf (.basic (.side 21 8 false (-1))),
.leaf (.last (5,true) 37),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 16 8 false (-1))),
.leaf (.basic (.side 16 8 false (0))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 17),
.split (5,true) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 8 19 true (0))),
.leaf (.basic (.side 17 8 false (4))),
.leaf (.basic (.side 22 8 false (2))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 28 8 false (2))),
.leaf (.basic (.side 19 8 false (3))),
.leaf (.basic (.side 19 8 false (1))),
.leaf (.basic (.side 16 8 false (3))),
.leaf (.basic (.side 25 8 false (1))),
.leaf (.basic (.side 22 8 false (4))),
.leaf (.basic (.side 23 8 false (1))),
.leaf (.basic (.side 8 17 true (0))),
.leaf (.basic (.side 24 8 false (0))),
.leaf (.basic (.side 22 8 false (4))),
.leaf (.basic (.side 23 8 false (1))),
.leaf (.basic (.side 21 8 false (1))),
.leaf (.basic (.side 57 8 false (-1))),
.leaf (.basic (.side 16 8 false (3))),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 16 8 false (2))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.split (5,false) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 16 8 false (0))),
.leaf (.basic (.side 16 8 false (0))),
.leaf (.basic (.side 17 8 false (0))),
.leaf (.basic (.side 13 3 false (1))),
.leaf (.basic (.side 8 18 false (3))),
.leaf (.basic (.side 17 8 false (1))),
.leaf (.basic (.side 19 8 false (-1))),
.leaf (.basic (.side 16 8 false (1))),
.leaf (.basic (.side 23 8 false (1))),
.leaf (.basic (.side 20 8 false (0))),
.leaf (.basic (.side 21 8 false (1))),
.leaf (.basic (.side 18 8 false (0))),
.leaf (.basic (.side 24 8 false (-2))),
.leaf (.basic (.side 21 8 false (1))),
.leaf (.basic (.side 9 14 false (3))),
.leaf (.basic (.side 19 8 false (1))),
.leaf (.last (5,true) 35),
.leaf (.basic (.side 14 2 true (-1))),
.leaf (.basic (.side 16 8 false (-1))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.split (5,true) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 16 8 false (0))),
.leaf (.basic (.side 20 8 false (2))),
.leaf (.basic (.side 16 8 false (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 17 8 false (3))),
.leaf (.basic (.side 8 14 true (0))),
.leaf (.basic (.side 17 8 false (1))),
.leaf (.basic (.side 8 8 true (0))),
.leaf (.basic (.side 20 8 false (0))),
.leaf (.basic (.side 30 8 false (2))),
.leaf (.basic (.side 20 8 false (0))),
.leaf (.basic (.side 8 17 true (0))),
.leaf (.basic (.side 22 8 false (0))),
.leaf (.basic (.side 26 8 false (2))),
.leaf (.basic (.side 21 8 false (1))),
.leaf (.basic (.side 19 8 false (1))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 8 10 true (0))),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.basic (.side 12 4 true (0))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C2
def codes : List Nat := [21,18,22,8,11,15,16,23,8,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 11 2 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C3
def codes : List Nat := [21,18,22,8,11,15,16,23,14,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
.leaf (.basic (.halt 14)),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.split (5,false) [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 4 32 false (5))),
.leaf (.basic (.side 16 6 false (2))),
.leaf (.basic (.side 22 6 false (0))),
.leaf (.basic (.side 10 7 false (3))),
.leaf (.last (5,true) 32),
.leaf (.basic (.side 19 6 false (1))),
.leaf (.basic (.side 19 6 false (-1))),
.leaf (.basic (.side 18 6 false (1))),
.leaf (.basic (.side 25 6 false (-1))),
.leaf (.basic (.side 9 13 true (-1))),
.leaf (.basic (.side 23 6 false (-1))),
.leaf (.basic (.side 9 13 true (-1))),
.leaf (.basic (.side 24 6 false (-2))),
.leaf (.last (5,true) 30),
.leaf (.basic (.side 23 6 false (-1))),
.leaf (.basic (.side 21 6 false (-1))),
.leaf (.basic (.side 25 6 false (-1))),
.leaf (.basic (.side 16 6 false (1))),
.leaf (.basic (.side 16 6 false (-1))),
.leaf (.basic (.side 16 6 false (0))),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 17),
.split (5,true) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 19 6 false (2))),
.leaf (.basic (.side 16 6 false (2))),
.leaf (.basic (.side 16 6 false (2))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 26 6 false (2))),
.leaf (.basic (.side 17 6 false (3))),
.leaf (.basic (.side 19 6 false (1))),
.leaf (.basic (.side 16 6 false (3))),
.leaf (.basic (.side 9 15 true (0))),
.leaf (.basic (.side 20 6 false (2))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 18 6 false (2))),
.leaf (.basic (.side 24 6 false (0))),
.leaf (.basic (.side 21 6 false (4))),
.leaf (.basic (.side 36 6 false (0))),
.leaf (.basic (.side 9 11 true (0))),
.leaf (.basic (.side 23 6 false (1))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 16 6 false (1))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 19),
.split (5,false) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 19 6 false (0))),
.leaf (.basic (.side 16 6 false (0))),
.leaf (.basic (.side 16 6 false (0))),
.leaf (.basic (.side 13 3 false (1))),
.leaf (.last (5,true) 30),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.basic (.side 19 6 false (-1))),
.leaf (.basic (.side 16 6 false (1))),
.leaf (.last (5,true) 32),
.leaf (.basic (.side 20 6 false (0))),
.leaf (.last (5,true) 30),
.leaf (.basic (.side 18 6 false (0))),
.leaf (.basic (.side 24 6 false (-2))),
.leaf (.last (5,true) 28),
.leaf (.last (5,true) 32),
.leaf (.last (5,true) 28),
.leaf (.basic (.side 23 6 false (-1))),
.leaf (.basic (.side 14 2 true (-1))),
.leaf (.basic (.side 16 6 false (-1))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 1 false (-1))),
.leaf (.last (5,true) 16),
.split (5,true) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 16 6 false (0))),
.leaf (.basic (.side 16 6 false (2))),
.leaf (.basic (.side 16 6 false (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 17 6 false (3))),
.leaf (.basic (.side 10 10 true (0))),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.basic (.side 10 6 true (0))),
.leaf (.basic (.side 20 6 false (0))),
.leaf (.basic (.side 19 6 false (2))),
.leaf (.basic (.side 20 6 false (0))),
.leaf (.basic (.side 17 6 false (2))),
.leaf (.basic (.side 22 6 false (0))),
.leaf (.basic (.side 24 6 false (2))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 9 11 true (0))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 14 2 true (0))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C4
def codes : List Nat := [21,18,22,8,11,15,16,23,20,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
.leaf (.basic (.halt 14)),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.leaf (.basic (.closed 0 [0,1,2,3,4])),
.split (5,true) [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 19 15 true (0))),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 26),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 12 4 true (1))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.split (5,true) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 2 23 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 2 21 true (2))),
.leaf (.basic (.side 17 13 false (1))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,1,64,64],[8,1,8,8,32,8,64],96⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.split (5,true) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 18 13 true (0))),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 33),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 29),
.leaf (.last (5,false) 26),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.split (5,true) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 10 6 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 2 23 true (2))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 2 21 true (2))),
.leaf (.basic (.side 27 11 false (1))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C5
def codes : List Nat := [21,18,22,8,11,15,16,23,3,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C6
def codes : List Nat := [21,18,22,8,11,15,16,23,9,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C7
def codes : List Nat := [21,18,22,8,11,15,16,23,15,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 16 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C8
def codes : List Nat := [21,18,22,8,11,15,16,23,21,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C9
def codes : List Nat := [21,18,22,8,11,15,16,23,4,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,4,64,64],[16,6,2,6,64,64,64],96⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C10
def codes : List Nat := [21,18,22,8,11,15,16,23,10,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 7 6 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C11
def codes : List Nat := [21,18,22,8,11,15,16,23,16,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,4,64,64],[16,6,2,6,64,64,64],96⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C12
def codes : List Nat := [21,18,22,8,11,15,16,23,22,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 4 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C13
def codes : List Nat := [21,18,22,8,11,15,16,23,5,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C14
def codes : List Nat := [21,18,22,8,11,15,16,23,11,0,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C14
