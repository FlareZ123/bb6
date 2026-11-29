import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C15
def codes : List Nat := [21,17,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 10 true (-1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C16
def codes : List Nat := [21,23,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 6 8 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C17
def codes : List Nat := [21,6,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 14 1 true (2))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 14 1 true (2))),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C18
def codes : List Nat := [21,12,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 14 3 true (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 14 1 true (4))),
.leaf (.basic (.side 25 1 false (1))),
.leaf (.basic (.side 14 1 true (4))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C19
def codes : List Nat := [21,18,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 25),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.last (5,false) 23),
.leaf (.basic (.side 21 5 false (1))),
.leaf (.basic (.side 4 14 true (1))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 15 10 true (-1))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 5 10 true (2))),
.leaf (.basic (.side 9 10 true (1))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 21 3 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C20
def codes : List Nat := [21,24,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 13 2 true (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 5 10 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 14 1 true (4))),
.leaf (.basic (.side 11 4 true (3))),
.leaf (.basic (.side 14 1 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C21
def codes : List Nat := [21,7,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 4 15 false (4))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 14 3 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 15 6 true (0))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 14 1 true (2))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 14 1 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C22
def codes : List Nat := [21,13,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 17 3 true (3))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 19 1 false (1))),
.leaf (.basic (.side 14 1 true (4))),
.leaf (.basic (.side 19 1 false (1))),
.leaf (.basic (.side 14 1 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C23
def codes : List Nat := [21,19,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 17 10 false (2))),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.basic (.side 20 8 false (2))),
.leaf (.basic (.side 17 16 false (3))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 15 6 true (0))),
.leaf (.basic (.side 2 19 true (2))),
.leaf (.basic (.side 15 10 true (-1))),
.leaf (.basic (.side 2 17 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 5 10 true (2))),
.leaf (.basic (.side 9 10 true (1))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 33),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 17 3 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C24
def codes : List Nat := [21,25,22,12,11,15,16,23,0,25,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 13 2 true (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 14 3 true (3))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 14 6 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 5 10 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 11 4 true (3))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 14 1 true (4))),
.leaf (.basic (.side 14 7 true (2))),
.leaf (.basic (.side 14 1 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C1.C24
