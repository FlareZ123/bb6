import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C0
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 12))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C1
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,44,70,96,122,123,124,125],
.leaf (.basic (.halt 14)),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.split (4,true) [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 13 6 true (2))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 17 13 false (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 16 12 true (-1))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 29),
.leaf (.basic (.side 14 2 true (3))),
.split (4,false) [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 13 6 true (3))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.last (4,true) 25),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 14 2 true (4))),
.leaf (.basic (.side 14 2 true (4))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 14 2 true (4))),
.split (4,true) [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 13 7 true (2))),
.leaf (.basic (.side 13 3 true (3))),
.leaf (.basic (.side 13 5 true (2))),
.leaf (.basic (.side 13 3 true (3))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 17 13 false (2))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,64,16,64],[8,6,2,6,8,1,64],112⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 4 17 false (4))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 31),
.leaf (.basic (.side 12 4 true (3))),
.split (4,false) [97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 13 3 true (3))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 11 5 true (3))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 13 4 true (3))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.basic (.side 14 2 true (4))),
.leaf (.last (4,true) 19),
.leaf (.basic (.side 14 2 true (4))),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C2
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 13 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C3
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 11 2 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C4
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 13 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C5
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C6
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 12 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C7
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,44,70,96,122,123,124,125],
.leaf (.basic (.halt 15)),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.split (4,true) [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 13 6 true (3))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 3 14 true (2))),
.leaf (.basic (.side 3 14 true (2))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 6 11 true (2))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 15 2 true (4))),
.split (4,false) [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 13 6 true (3))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 6 11 true (2))),
.leaf (.basic (.side 3 14 true (2))),
.leaf (.basic (.side 10 14 true (2))),
.leaf (.basic (.side 6 11 true (2))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 15 2 true (5))),
.split (4,true) [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 4 14 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 8 9 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 10 17 true (2))),
.leaf (.basic (.side 5 12 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 12 5 true (3))),
.split (4,false) [97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 11 6 true (3))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 13 4 true (3))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 2 15 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 3 14 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.basic (.side 12 5 true (3))),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.basic (.side 10 8 true (2))),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C8
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 1 12 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C9
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,44,70,96,122,123,124,125],
.leaf (.basic (.halt 18)),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.split (4,true) [19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 14 6 true (2))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 21 17 false (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 20 16 true (-1))),
.leaf (.basic (.side 6 14 true (2))),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 42),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 41),
.leaf (.basic (.side 18 2 true (3))),
.split (4,false) [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 14 6 true (2))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 6 14 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.last (4,true) 33),
.leaf (.basic (.side 6 14 true (2))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 19 1 true (5))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 19 1 true (5))),
.leaf (.basic (.side 18 2 true (4))),
.leaf (.basic (.side 18 2 true (4))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 18 2 true (4))),
.split (4,true) [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 14 7 true (2))),
.leaf (.basic (.side 17 3 true (3))),
.leaf (.basic (.side 16 5 true (2))),
.leaf (.basic (.side 17 3 true (3))),
.leaf (.basic (.side 4 17 true (2))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 8 12 true (2))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 9 17 true (2))),
.leaf (.basic (.side 13 7 true (2))),
.leaf (.basic (.side 9 15 true (2))),
.leaf (.basic (.side 15 5 true (2))),
.leaf (.basic (.side 21 17 false (2))),
.leaf (.basic (.side 5 15 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,64,16,64],[10,6,2,6,8,4,64],112⟩),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 42),
.leaf (.basic (.side 2 19 true (2))),
.leaf (.last (4,false) 54),
.leaf (.basic (.side 12 8 true (2))),
.split (4,false) [97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 17 3 true (3))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 15 7 true (2))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 16 4 true (2))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 15 5 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 19 1 true (5))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 19 1 true (5))),
.leaf (.basic (.side 12 8 true (2))),
.leaf (.basic (.side 18 2 true (4))),
.leaf (.last (4,true) 27),
.leaf (.basic (.side 18 2 true (4))),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5])),
.leaf (.basic (.closed 0 [0,1,2,3,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C10
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C11
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 7 6 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C12
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C13
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 5 8 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C14
def codes : List Nat := [21,25,22,8,11,15,16,23,0,0,0,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 3 10 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C24.C14
