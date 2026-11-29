import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C15
def codes : List Nat := [21,17,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C16
def codes : List Nat := [21,23,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C17
def codes : List Nat := [21,6,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 19 3 false (1))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 17 3 false (1))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 29 3 false (1))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 25 3 false (1))),
.leaf (.basic (.side 22 3 false (0))),
.leaf (.basic (.side 33 3 false (1))),
.leaf (.basic (.side 16 13 false (3))),
.leaf (.basic (.side 29 3 false (1))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 21 3 false (1))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.basic (.side 8 11 false (3))),
.leaf (.basic (.side 0 29 true (0))),
.leaf (.basic (.side 17 3 false (0))),
.leaf (.basic (.side 0 23 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C18
def codes : List Nat := [21,12,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 17 3 true (4))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 14 7 true (3))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 4 14 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 11 13 true (2))),
.leaf (.basic (.side 6 12 true (2))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 0 19 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C19
def codes : List Nat := [21,18,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 19 3 false (1))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 26 3 false (2))),
.leaf (.basic (.side 17 3 false (1))),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 29 3 false (1))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 25 3 false (1))),
.leaf (.basic (.side 22 3 false (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 21 3 false (1))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.basic (.side 8 11 false (3))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 17 3 false (0))),
.leaf (.basic (.side 0 20 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C20
def codes : List Nat := [21,24,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 16 13 false (3))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 10 6 true (2))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 23),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 27 11 false (2))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 16 5 false (2))),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.last (4,false) 44),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 17 5 false (1))),
.leaf (.basic (.side 0 18 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C21
def codes : List Nat := [21,7,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 20 7 false (1))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 15 13 false (1))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 15 11 false (1))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 42 19 false (3))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 0 19 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C22
def codes : List Nat := [21,13,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 16 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C23
def codes : List Nat := [21,19,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 15 12 false (1))),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 20 7 false (1))),
.leaf (.last (4,false) 21),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,1,64],[8,16,8,8,8,8,64],80⟩),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,1,64],[8,16,8,8,8,8,64],80⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.basic (.side 32 50 false (5))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 0 18 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C24
def codes : List Nat := [21,25,22,12,11,15,16,23,0,19,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 13 2 true (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 14 21 false (4))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 16 5 false (2))),
.leaf (.basic (.side 0 16 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C4.C24
