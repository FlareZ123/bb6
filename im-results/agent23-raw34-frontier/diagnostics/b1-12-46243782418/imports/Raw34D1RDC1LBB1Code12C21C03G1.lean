import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C15
def codes : List Nat := [21,17,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 11 false (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C16
def codes : List Nat := [21,23,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 29)),
.leaf (.basic (.side 8 23 false (3))),
.leaf (.basic (.side 51 11 true (3))),
.leaf (.basic (.side 10 21 false (3))),
.leaf (.basic (.side 9 25 true (-1))),
.leaf (.far 1 true ⟨0,[0,0],[3,3,3,4,2,1,64],[3,3,2,3,32,64,64],64⟩),
.leaf (.basic (.side 36 28 true (4))),
.leaf (.basic (.side 16 15 false (2))),
.leaf (.basic (.side 1 57 true (-1))),
.leaf (.basic (.side 9 29 true (-1))),
.leaf (.basic (.side 39 23 true (1))),
.leaf (.basic (.side 9 27 true (-1))),
.leaf (.basic (.side 30 35 true (0))),
.leaf (.basic (.side 23 10 false (1))),
.leaf (.basic (.side 51 11 true (3))),
.leaf (.basic (.side 23 10 false (1))),
.leaf (.basic (.side 9 25 true (-1))),
.leaf (.basic (.side 25 6 false (1))),
.leaf (.basic (.side 44 1 true (4))),
.leaf (.basic (.side 25 6 false (1))),
.leaf (.last (5,true) 31),
.leaf (.basic (.side 19 11 false (2))),
.leaf (.last (5,true) 30),
.leaf (.far 1 true ⟨0,[0,0],[3,3,3,4,32,1,64],[3,1,2,3,32,64,64],64⟩),
.leaf (.last (5,true) 30)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C17
def codes : List Nat := [21,6,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 18)),
.leaf (.last (5,true) 32),
.leaf (.basic (.side 0 24 true (-2))),
.leaf (.last (5,true) 28),
.leaf (.last (5,true) 51),
.leaf (.last (5,true) 57),
.leaf (.basic (.side 18 30 true (0))),
.leaf (.basic (.side 14 15 false (0))),
.leaf (.basic (.side 8 18 false (3))),
.leaf (.basic (.side 14 49 false (1))),
.leaf (.basic (.side 31 23 true (1))),
.leaf (.basic (.side 55 29 false (-1))),
.leaf (.basic (.side 4 26 false (4))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 34 11 true (2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 31 17 false (0))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 30 1 true (4))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.last (5,true) 21),
.leaf (.basic (.side 15 7 false (0))),
.leaf (.basic (.side 10 18 false (3))),
.leaf (.basic (.side 19 7 false (-1))),
.leaf (.basic (.side 12 10 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C18
def codes : List Nat := [21,12,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.basic (.side 47 25 false (3))),
.leaf (.basic (.side 0 34 true (-1))),
.leaf (.basic (.side 44 3 true (-2))),
.leaf (.basic (.side 41 23 true (1))),
.leaf (.basic (.side 1 21 false (4))),
.leaf (.basic (.side 23 26 true (1))),
.leaf (.basic (.side 14 11 false (2))),
.leaf (.basic (.side 4 19 true (-1))),
.leaf (.basic (.side 14 17 false (2))),
.leaf (.basic (.side 28 23 true (2))),
.leaf (.basic (.side 14 15 false (2))),
.leaf (.basic (.side 44 15 true (4))),
.leaf (.basic (.side 17 10 false (1))),
.leaf (.basic (.side 38 11 true (2))),
.leaf (.basic (.side 17 10 false (1))),
.leaf (.basic (.side 14 13 false (2))),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.basic (.side 28 1 true (4))),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.last (5,true) 25),
.leaf (.basic (.side 15 7 false (1))),
.leaf (.last (5,true) 26),
.leaf (.basic (.side 15 7 false (1))),
.leaf (.last (5,true) 36)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C19
def codes : List Nat := [21,18,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 18)),
.leaf (.basic (.side 8 12 false (3))),
.leaf (.basic (.side 18 2 true (0))),
.leaf (.basic (.side 10 10 false (3))),
.leaf (.basic (.side 13 11 false (1))),
.leaf (.last (5,true) 55),
.leaf (.basic (.side 18 28 true (0))),
.leaf (.basic (.side 14 15 false (0))),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.basic (.side 48 13 false (-2))),
.leaf (.basic (.side 37 23 true (2))),
.leaf (.basic (.side 50 11 false (-2))),
.leaf (.last (5,true) 50),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 32 11 true (2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 9 22 false (3))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 34 1 true (4))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 15 7 false (0))),
.leaf (.last (5,true) 19),
.leaf (.basic (.side 19 7 false (-1))),
.leaf (.last (5,true) 19)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C20
def codes : List Nat := [21,24,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 41),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 16 8 false (0))),
.leaf (.basic (.side 12 4 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C21
def codes : List Nat := [21,7,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 false (4))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 27),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 20)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C22
def codes : List Nat := [21,13,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 29),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.last (4,false) 41),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 37),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 33),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 25),
.leaf (.basic (.side 15 7 false (1))),
.leaf (.basic (.side 18 3 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C23
def codes : List Nat := [21,19,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 18 6 false (1))),
.leaf (.basic (.side 15 6 false (1))),
.leaf (.basic (.side 15 6 false (1))),
.leaf (.basic (.side 13 2 true (0))),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 22),
.leaf (.basic (.side 15 6 false (2))),
.leaf (.basic (.side 23 6 false (2))),
.leaf (.last (4,false) 23),
.leaf (.basic (.side 21 6 false (2))),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 27),
.leaf (.last (4,false) 24),
.leaf (.basic (.side 9 13 false (3))),
.leaf (.basic (.side 19 6 false (2))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 17 6 false (4))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.basic (.side 20 5 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C24
def codes : List Nat := [21,25,22,12,11,15,16,23,0,7,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 12 4 true (1))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 13 2 true (1))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 25),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 33),
.leaf (.last (4,false) 29),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 25),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 18 3 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C21.C3.C24
