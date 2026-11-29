import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C15
def codes : List Nat := [21,7,22,8,11,15,16,23,0,17,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.last (5,true) 36),
.leaf (.basic (.side 14 17 false (2))),
.leaf (.basic (.side 17 17 false (2))),
.leaf (.basic (.side 8 15 false (3))),
.leaf (.basic (.side 14 23 false (2))),
.leaf (.basic (.side 14 21 false (3))),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 14 33 true (-1))),
.leaf (.basic (.side 17 10 false (1))),
.leaf (.basic (.side 46 20 false (3))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.basic (.side 14 10 false (2))),
.leaf (.basic (.side 17 8 false (1))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.basic (.side 14 37 true (-1))),
.leaf (.basic (.side 21 1 false (-1))),
.leaf (.basic (.side 9 19 false (3))),
.leaf (.basic (.side 20 2 false (0))),
.leaf (.basic (.side 20 2 true (-1))),
.leaf (.basic (.side 20 2 false (0))),
.leaf (.basic (.side 14 12 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C16
def codes : List Nat := [21,7,22,8,11,15,16,23,0,23,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.last (5,true) 34),
.leaf (.basic (.side 15 15 false (2))),
.leaf (.basic (.side 15 25 false (2))),
.leaf (.basic (.side 8 13 false (3))),
.leaf (.basic (.side 15 21 false (1))),
.leaf (.basic (.side 15 19 false (3))),
.leaf (.basic (.side 15 6 false (1))),
.leaf (.basic (.side 4 17 false (4))),
.leaf (.basic (.side 15 12 false (1))),
.leaf (.basic (.side 15 31 true (-1))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 6 37 false (5))),
.leaf (.basic (.side 15 11 false (1))),
.leaf (.basic (.side 15 11 false (1))),
.leaf (.basic (.side 14 10 false (2))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 36 11 true (2))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 9 15 false (3))),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.basic (.side 18 2 true (-1))),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.basic (.side 15 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C17
def codes : List Nat := [21,7,22,8,11,15,16,23,0,6,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 false (4))),
.leaf (.basic (.side 0 37 true (-1))),
.leaf (.last (5,true) 32),
.leaf (.basic (.side 37 17 false (3))),
.leaf (.basic (.side 14 14 false (1))),
.leaf (.basic (.side 38 24 true (1))),
.leaf (.basic (.side 15 6 false (-1))),
.leaf (.basic (.side 1 15 false (4))),
.leaf (.basic (.side 15 12 false (0))),
.leaf (.basic (.side 34 25 true (0))),
.leaf (.basic (.side 15 10 false (0))),
.leaf (.basic (.side 14 13 false (2))),
.leaf (.basic (.side 15 11 false (-1))),
.leaf (.basic (.side 15 11 false (1))),
.leaf (.basic (.side 15 10 false (0))),
.leaf (.basic (.side 15 8 false (0))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 15 2 true (-1))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 14 3 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C18
def codes : List Nat := [21,7,22,8,11,15,16,23,0,12,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 4 26 true (1))),
.leaf (.basic (.side 1 20 true (1))),
.leaf (.basic (.side 21 6 false (1))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 27 12 false (2))),
.leaf (.basic (.side 20 11 true (2))),
.leaf (.basic (.side 25 10 false (2))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 15 11 false (1))),
.leaf (.basic (.side 9 46 true (0))),
.leaf (.basic (.side 18 10 false (0))),
.leaf (.basic (.side 23 8 false (2))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.side 17 2 false (1))),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.basic (.side 17 2 false (1))),
.leaf (.last (5,true) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C19
def codes : List Nat := [21,7,22,8,11,15,16,23,0,18,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 0 30 false (4))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 4 25 false (4))),
.leaf (.basic (.side 0 53 true (-1))),
.leaf (.basic (.side 15 6 false (-1))),
.leaf (.basic (.side 10 136 false (7))),
.leaf (.basic (.side 35 12 false (-1))),
.leaf (.basic (.side 29 43 true (-1))),
.leaf (.basic (.side 31 10 false (-1))),
.leaf (.basic (.side 82 18 false (-2))),
.leaf (.basic (.side 15 11 false (-1))),
.leaf (.basic (.side 19 11 false (1))),
.leaf (.basic (.side 9 14 false (3))),
.leaf (.basic (.side 27 8 false (-1))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (5,true) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C20
def codes : List Nat := [21,7,22,8,11,15,16,23,0,24,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 1 20 true (1))),
.leaf (.basic (.side 20 6 false (1))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 15 12 false (1))),
.leaf (.basic (.side 20 11 true (2))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.basic (.side 9 34 true (1))),
.leaf (.basic (.side 24 10 false (2))),
.leaf (.basic (.side 23 8 false (1))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C21
def codes : List Nat := [21,7,22,8,11,15,16,23,0,7,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 false (4))),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.basic (.side 4 15 true (-1))),
.leaf (.basic (.side 4 13 true (0))),
.leaf (.last (4,false) 29),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 28),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 22),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C22
def codes : List Nat := [21,7,22,8,11,15,16,23,0,13,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (5,true) 46),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 16 6 false (1))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 16 12 false (0))),
.leaf (.basic (.side 14 11 true (1))),
.leaf (.basic (.side 16 10 false (0))),
.leaf (.basic (.side 14 11 true (1))),
.leaf (.basic (.side 16 11 false (1))),
.leaf (.basic (.side 27 11 false (2))),
.leaf (.basic (.side 16 10 false (2))),
.leaf (.basic (.side 17 8 false (1))),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.basic (.side 20 1 true (4))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 20 1 true (4))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 12 4 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C23
def codes : List Nat := [21,7,22,8,11,15,16,23,0,19,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.last (4,false) 27),
.leaf (.last (4,false) 24),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 27),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 13 2 true (0))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 12 4 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C24
def codes : List Nat := [21,7,22,8,11,15,16,23,0,25,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C24
