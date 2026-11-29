import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C0
def codes : List Nat := [21,1,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C1
def codes : List Nat := [21,2,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 13 false (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C2
def codes : List Nat := [21,8,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 2 16 true (1))),
.leaf (.basic (.side 15 23 true (3))),
.leaf (.basic (.side 4 14 true (1))),
.leaf (.basic (.side 2 16 true (1))),
.leaf (.basic (.side 29 10 false (1))),
.leaf (.basic (.side 20 11 true (4))),
.leaf (.basic (.side 29 10 false (1))),
.leaf (.basic (.side 6 12 true (1))),
.leaf (.last (5,true) 26),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.last (5,true) 26),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 15 4 true (3))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C3
def codes : List Nat := [21,14,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C4
def codes : List Nat := [21,20,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 2 16 true (1))),
.leaf (.basic (.side 15 23 true (3))),
.leaf (.basic (.side 4 14 true (1))),
.leaf (.basic (.side 2 16 true (1))),
.leaf (.basic (.side 9 10 true (1))),
.leaf (.basic (.side 20 11 true (4))),
.leaf (.basic (.side 0 31 true (0))),
.leaf (.basic (.side 6 12 true (1))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 15 4 true (3))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C5
def codes : List Nat := [21,3,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 17 11 false (2))),
.leaf (.basic (.side 40 27 true (2))),
.leaf (.basic (.side 17 11 false (2))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 16 11 false (3))),
.leaf (.basic (.side 23 11 false (9))),
.leaf (.basic (.side 24 11 false (1))),
.leaf (.basic (.side 1 19 true (0))),
.leaf (.basic (.side 9 66 true (0))),
.leaf (.basic (.side 25 23 true (2))),
.leaf (.basic (.side 9 58 true (0))),
.leaf (.basic (.side 23 50 true (0))),
.leaf (.basic (.side 19 10 false (1))),
.leaf (.basic (.side 30 11 true (2))),
.leaf (.basic (.side 22 11 false (2))),
.leaf (.basic (.side 9 50 true (0))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.basic (.side 26 1 true (4))),
.leaf (.basic (.side 15 1 false (1))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 20 11 false (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 18 11 false (1))),
.leaf (.last (5,true) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C6
def codes : List Nat := [21,9,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 21 3 true (3))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 8 16 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 14 13 true (2))),
.leaf (.basic (.side 14 23 true (2))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 2 21 true (1))),
.leaf (.basic (.side 32 10 false (2))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 14 9 true (2))),
.leaf (.basic (.side 16 6 false (2))),
.leaf (.basic (.side 20 1 true (4))),
.leaf (.basic (.side 16 6 false (2))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 12 8 true (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 10 8 true (1))),
.leaf (.last (5,true) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C7
def codes : List Nat := [21,15,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 8 13 false (3))),
.leaf (.basic (.side 0 32 true (-1))),
.leaf (.basic (.side 10 11 false (3))),
.leaf (.basic (.side 17 50 true (-1))),
.leaf (.basic (.side 4 17 false (4))),
.leaf (.basic (.side 14 25 true (-1))),
.leaf (.basic (.side 14 14 false (1))),
.leaf (.basic (.side 1 23 true (-1))),
.leaf (.basic (.side 8 37 false (5))),
.leaf (.basic (.side 29 23 true (2))),
.leaf (.basic (.side 8 33 false (5))),
.leaf (.basic (.side 8 29 false (5))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 34 11 true (2))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 8 29 false (5))),
.leaf (.basic (.side 15 6 false (1))),
.leaf (.basic (.side 30 1 true (4))),
.leaf (.basic (.side 15 6 false (1))),
.leaf (.last (5,true) 21),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.last (5,true) 20)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C8
def codes : List Nat := [21,21,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 21 3 true (3))),
.leaf (.basic (.side 1 16 true (1))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 14 13 true (2))),
.leaf (.basic (.side 14 23 true (2))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 2 21 true (1))),
.leaf (.basic (.side 17 10 false (1))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 17 10 false (1))),
.leaf (.basic (.side 14 9 true (2))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 20 1 true (4))),
.leaf (.last (5,true) 18),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 12 4 true (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 10 8 true (1))),
.leaf (.last (5,true) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C9
def codes : List Nat := [21,4,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.basic (.side 16 19 false (3))),
.leaf (.basic (.side 23 15 true (1))),
.leaf (.basic (.side 16 15 false (2))),
.leaf (.basic (.side 33 21 false (1))),
.leaf (.basic (.side 53 132 false (5))),
.leaf (.basic (.side 33 32 true (2))),
.leaf (.basic (.side 16 19 false (0))),
.leaf (.basic (.side 40 39 true (0))),
.leaf (.basic (.side 63 89 false (5))),
.leaf (.basic (.side 35 23 true (1))),
.leaf (.basic (.side 59 81 false (5))),
.leaf (.basic (.side 46 39 true (0))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 38 11 true (2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 55 73 false (5))),
.leaf (.basic (.side 18 6 false (0))),
.leaf (.basic (.side 34 1 true (4))),
.leaf (.basic (.side 18 6 false (0))),
.leaf (.last (5,true) 25),
.leaf (.basic (.side 16 15 false (0))),
.leaf (.last (5,true) 42),
.leaf (.basic (.side 9 86 false (3))),
.leaf (.last (5,true) 50)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C10
def codes : List Nat := [21,10,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 29)),
.leaf (.basic (.side 59 37 false (3))),
.leaf (.basic (.side 0 46 true (-1))),
.leaf (.basic (.side 68 3 true (-2))),
.leaf (.basic (.side 57 35 true (1))),
.leaf (.basic (.side 1 29 false (4))),
.leaf (.basic (.side 31 30 true (1))),
.leaf (.basic (.side 15 15 false (2))),
.leaf (.basic (.side 4 27 true (-1))),
.leaf (.basic (.side 14 21 false (2))),
.leaf (.basic (.side 36 23 true (2))),
.leaf (.basic (.side 14 19 false (2))),
.leaf (.basic (.side 52 19 true (4))),
.leaf (.basic (.side 21 10 false (1))),
.leaf (.basic (.side 46 11 true (2))),
.leaf (.basic (.side 21 10 false (1))),
.leaf (.basic (.side 14 17 false (2))),
.leaf (.basic (.side 25 6 false (1))),
.leaf (.basic (.side 36 1 true (4))),
.leaf (.basic (.side 25 6 false (1))),
.leaf (.last (5,true) 33),
.leaf (.basic (.side 19 11 false (1))),
.leaf (.last (5,true) 34),
.leaf (.basic (.side 19 11 false (1))),
.leaf (.last (5,true) 52)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C11
def codes : List Nat := [21,16,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.basic (.side 8 16 false (3))),
.leaf (.basic (.side 40 13 true (2))),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.basic (.side 16 19 false (1))),
.leaf (.basic (.side 154 57 false (5))),
.leaf (.basic (.side 31 30 true (2))),
.leaf (.basic (.side 16 17 false (0))),
.leaf (.basic (.side 16 65 true (-2))),
.leaf (.far 1 true ⟨0,[0,0],[7,7,7,4,4,1,64],[4,7,2,7,32,64,64],64⟩),
.leaf (.basic (.side 41 23 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[7,7,7,4,4,1,64],[4,7,2,7,32,64,64],64⟩),
.leaf (.basic (.side 37 37 true (1))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 36 11 true (2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 179 112 false (6))),
.leaf (.basic (.side 18 6 false (0))),
.leaf (.basic (.side 38 1 true (4))),
.leaf (.basic (.side 18 6 false (0))),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 16 13 false (0))),
.leaf (.last (5,true) 23),
.leaf (.basic (.side 16 21 false (3))),
.leaf (.last (5,true) 23)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C12
def codes : List Nat := [21,22,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 25)),
.leaf (.basic (.side 53 31 false (3))),
.leaf (.basic (.side 0 40 true (-1))),
.leaf (.basic (.side 56 3 true (-2))),
.leaf (.basic (.side 49 29 true (1))),
.leaf (.basic (.side 1 25 false (4))),
.leaf (.basic (.side 27 28 true (1))),
.leaf (.basic (.side 14 13 false (2))),
.leaf (.basic (.side 4 23 true (-1))),
.leaf (.basic (.side 14 19 false (2))),
.leaf (.basic (.side 32 23 true (2))),
.leaf (.basic (.side 14 17 false (2))),
.leaf (.basic (.side 48 17 true (4))),
.leaf (.basic (.side 19 10 false (1))),
.leaf (.basic (.side 42 11 true (2))),
.leaf (.basic (.side 19 10 false (1))),
.leaf (.basic (.side 14 15 false (2))),
.leaf (.basic (.side 21 6 false (1))),
.leaf (.basic (.side 32 1 true (4))),
.leaf (.basic (.side 21 6 false (1))),
.leaf (.last (5,true) 29),
.leaf (.basic (.side 17 9 false (1))),
.leaf (.last (5,true) 30),
.leaf (.basic (.side 17 9 false (1))),
.leaf (.last (5,true) 44)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C13
def codes : List Nat := [21,5,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 24)),
.leaf (.basic (.side 8 18 false (3))),
.leaf (.basic (.side 14 25 false (1))),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.basic (.side 14 23 false (1))),
.leaf (.basic (.side 55 109 false (7))),
.leaf (.basic (.side 14 119 true (-5))),
.leaf (.basic (.side 14 19 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[15,15,15,4,15,1,64],[8,15,2,15,32,64,64],64⟩),
.leaf (.basic (.side 40 33 false (2))),
.leaf (.basic (.side 43 23 true (2))),
.leaf (.basic (.side 38 29 false (2))),
.leaf (.basic (.side 14 43 false (5))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 38 11 true (2))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 36 25 false (2))),
.leaf (.basic (.side 20 6 false (0))),
.leaf (.basic (.side 40 1 true (4))),
.leaf (.basic (.side 20 6 false (0))),
.leaf (.last (5,true) 26),
.leaf (.basic (.side 14 15 false (1))),
.leaf (.last (5,true) 25),
.leaf (.basic (.side 14 15 false (1))),
.leaf (.last (5,true) 25)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C14
def codes : List Nat := [21,11,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 33)),
.leaf (.basic (.side 8 27 false (3))),
.leaf (.basic (.side 38 14 true (2))),
.leaf (.basic (.side 10 25 false (3))),
.leaf (.basic (.side 48 21 true (3))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,2,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.basic (.side 40 30 true (4))),
.leaf (.basic (.side 17 17 false (2))),
.leaf (.basic (.side 1 65 true (-1))),
.leaf (.basic (.side 9 33 true (-1))),
.leaf (.basic (.side 43 23 true (1))),
.leaf (.basic (.side 9 31 true (-1))),
.leaf (.basic (.side 34 37 true (0))),
.leaf (.basic (.side 24 10 false (2))),
.leaf (.basic (.side 57 11 true (3))),
.leaf (.basic (.side 24 10 false (2))),
.leaf (.basic (.side 9 29 true (-1))),
.leaf (.basic (.side 29 6 false (1))),
.leaf (.basic (.side 48 1 true (4))),
.leaf (.basic (.side 29 6 false (1))),
.leaf (.last (5,true) 35),
.leaf (.basic (.side 21 13 false (2))),
.leaf (.last (5,true) 34),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,32,1,64],[1,1,2,3,32,64,64],64⟩),
.leaf (.last (5,true) 34)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C14
