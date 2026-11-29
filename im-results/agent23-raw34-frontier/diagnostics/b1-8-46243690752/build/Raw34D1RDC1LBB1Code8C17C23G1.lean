import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C15
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,17]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 14 11 false (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C16
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,23]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 27)),
.leaf (.basic (.side 16 14 false (2))),
.leaf (.basic (.side 25 3 false (1))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.last (4,true) 29),
.leaf (.basic (.side 16 18 false (2))),
.leaf (.basic (.side 0 57 true (-1))),
.leaf (.basic (.side 23 6 false (1))),
.leaf (.basic (.side 0 57 true (-1))),
.leaf (.basic (.side 21 11 false (2))),
.leaf (.basic (.side 23 7 false (1))),
.leaf (.basic (.side 21 9 false (2))),
.leaf (.basic (.side 23 5 false (1))),
.leaf (.basic (.side 23 11 false (1))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 14 18 false (3))),
.leaf (.basic (.side 21 7 false (2))),
.leaf (.basic (.side 26 2 false (0))),
.leaf (.last (4,true) 28),
.leaf (.basic (.side 26 2 false (0))),
.leaf (.last (4,true) 28),
.leaf (.basic (.side 27 1 false (-1))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 27 1 false (-1))),
.leaf (.basic (.side 22 7 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C17
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,6]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 false (4))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 21 true (-1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C18
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,12]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 27),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.last (5,false) 39),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 35),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 31),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 18 3 true (4))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C19
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 28),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 25),
.leaf (.last (5,false) 22),
.leaf (.basic (.side 9 13 false (3))),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 20 5 true (2))),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.basic (.side 13 2 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C20
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,24]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 23),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 4 11 true (1))),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 31),
.leaf (.last (5,false) 27),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 18 3 true (4))),
.leaf (.basic (.side 12 4 true (1))),
.leaf (.last (5,false) 15),
.leaf (.basic (.side 13 2 true (1))),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C21
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,7]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,true) 30),
.leaf (.basic (.side 0 36 true (-1))),
.leaf (.basic (.side 5 1 true (4))),
.leaf (.basic (.side 8 9 false (3))),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,2,64],[16,34,2,34,64,32,64],64⟩),
.leaf (.basic (.side 0 65 true (-1))),
.leaf (.basic (.side 15 6 false (-1))),
.leaf (.basic (.side 4 13 false (4))),
.leaf (.basic (.side 23 11 false (-1))),
.leaf (.basic (.side 22 7 false (2))),
.leaf (.basic (.side 21 9 false (-1))),
.leaf (.basic (.side 27 11 false (1))),
.leaf (.basic (.side 15 11 false (-1))),
.leaf (.basic (.side 18 9 false (1))),
.leaf (.basic (.side 14 22 false (0))),
.leaf (.basic (.side 19 7 false (-1))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 14 3 false (0))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C22
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,13]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 27 true (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 22 6 false (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 40 11 false (0))),
.leaf (.basic (.side 44 7 false (4))),
.leaf (.basic (.side 36 9 false (0))),
.leaf (.basic (.side 46 5 false (5))),
.leaf (.basic (.side 28 11 false (2))),
.leaf (.basic (.side 55 9 false (7))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 9 34 true (0))),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 16),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C23
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,19]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 15 3 false (0))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 51 94 true (-1))),
.leaf (.basic (.side 0 25 true (-1))),
.leaf (.basic (.side 15 6 false (-1))),
.leaf (.basic (.side 14 5 false (1))),
.leaf (.basic (.side 9 15 false (3))),
.leaf (.basic (.side 15 7 false (0))),
.leaf (.basic (.side 9 13 false (3))),
.leaf (.basic (.side 15 5 false (0))),
.leaf (.basic (.side 15 11 false (-1))),
.leaf (.basic (.side 29 9 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,8,64],[16,46,2,46,64,32,64],64⟩),
.leaf (.basic (.side 9 11 false (3))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 16),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C24
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,25]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.last (4,true) 17),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 23 11 false (1))),
.leaf (.basic (.side 27 19 true (3))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 2 21 true (1))),
.leaf (.basic (.side 27 11 false (1))),
.leaf (.basic (.side 5 11 true (1))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (1))),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C24
