import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C0
def codes : List Nat := [21,1,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C1
def codes : List Nat := [21,2,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 13 7 true (2))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 17 3 true (3))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 15 6 true (3))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 7 13 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 5 15 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 18 2 true (4))),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 11 9 true (2))),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 23),
.leaf (.basic (.side 19 1 true (5))),
.leaf (.basic (.side 17 5 true (3))),
.leaf (.basic (.side 19 1 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C2
def codes : List Nat := [21,8,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C3
def codes : List Nat := [21,14,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 13 5 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 15 6 true (3))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 7 11 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 5 13 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 16 2 true (4))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 11 7 true (2))),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 14 5 true (2))),
.leaf (.basic (.side 17 1 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C4
def codes : List Nat := [21,20,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 15 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C5
def codes : List Nat := [21,3,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C6
def codes : List Nat := [21,9,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (5,false) 28),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C7
def codes : List Nat := [21,15,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 6 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C8
def codes : List Nat := [21,21,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.last (5,false) 26),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (5,false) 22),
.leaf (.basic (.side 15 1 true (5))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C9
def codes : List Nat := [21,4,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C10
def codes : List Nat := [21,10,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 2 19 true (2))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 17 3 true (3))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 14 6 true (3))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 7 13 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 5 15 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 18 2 true (4))),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 11 9 true (3))),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 23),
.leaf (.basic (.side 19 1 true (5))),
.leaf (.basic (.side 17 5 true (3))),
.leaf (.basic (.side 19 1 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C11
def codes : List Nat := [21,16,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C12
def codes : List Nat := [21,22,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 2 17 true (2))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 13 5 true (3))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 14 6 true (3))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 7 11 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 5 13 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 16 2 true (4))),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 11 7 true (3))),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 15 5 true (3))),
.leaf (.basic (.side 17 1 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C13
def codes : List Nat := [21,5,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 15 11 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C14
def codes : List Nat := [21,11,22,12,11,15,16,23,0,25,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 5 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C24.C3.C14
