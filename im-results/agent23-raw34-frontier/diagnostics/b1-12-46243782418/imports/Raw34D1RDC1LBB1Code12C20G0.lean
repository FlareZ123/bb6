import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,1,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,2,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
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
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.last (5,false) 22),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 17 13 false (3))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 25 12 true (0))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 0 20 false (5))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,false) 27),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.split (5,false) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 12 7 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 19 9 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 8 13 true (2))),
.leaf (.basic (.side 13 3 true (4))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 15 1 true (5))),
.split (5,true) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.last (5,false) 23),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 26 12 true (-1))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.basic (.side 9 21 true (0))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 4 18 false (5))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 31),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 17),
.split (5,false) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 14 2 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 12 5 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 16 8 true (3))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 12 4 true (4))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 11 5 true (3))),
.leaf (.basic (.side 13 3 true (4))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 1 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,8,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,14,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,48,74,100],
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
.leaf (.basic (.side 4 14 true (2))),
.leaf (.basic (.side 16 3 true (4))),
.leaf (.last (5,false) 24),
.leaf (.basic (.side 16 3 true (4))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 38),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 31 21 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 17 13 false (3))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 31 11 true (3))),
.leaf (.basic (.side 19 9 true (2))),
.leaf (.last (5,false) 31),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.split (5,true) [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 16 3 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 12 7 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 19 9 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 19 3 true (2))),
.leaf (.basic (.side 16 3 true (5))),
.leaf (.basic (.side 10 11 true (2))),
.leaf (.basic (.side 13 3 true (4))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.split (5,true) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 8 9 true (2))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 10 7 true (2))),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 18 7 true (2))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 7 9 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 34 11 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 23 true (0))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 10 14 false (5))),
.leaf (.basic (.side 11 5 true (3))),
.leaf (.basic (.side 24 7 true (2))),
.leaf (.basic (.side 11 5 true (3))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.split (5,true) [101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 14 2 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 16 3 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 12 5 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 16 8 true (3))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 12 4 true (4))),
.leaf (.basic (.side 16 3 true (5))),
.leaf (.basic (.side 11 5 true (3))),
.leaf (.basic (.side 13 3 true (4))),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,20,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 14 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,3,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,9,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,15,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,21,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,4,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,10,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,16,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,22,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,5,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,11,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C14
