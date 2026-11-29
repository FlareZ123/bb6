import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C0
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C1
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 17 7 false (-1))),
.leaf (.basic (.side 14 3 false (0))),
.leaf (.basic (.side 18 7 false (-1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 22 7 false (-1))),
.leaf (.basic (.side 18 7 false (2))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 8 18 false (3))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.basic (.side 14 9 false (0))),
.leaf (.basic (.side 14 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 9 false (0))),
.leaf (.basic (.side 23 7 false (-1))),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.last (4,true) 57),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 13 4 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C2
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 14 10 false (2))),
.leaf (.basic (.side 17 3 false (1))),
.leaf (.basic (.side 14 8 false (2))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 14 14 false (2))),
.leaf (.basic (.side 4 19 true (-1))),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.basic (.side 4 19 true (-1))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.basic (.side 17 7 false (1))),
.leaf (.basic (.side 17 9 false (1))),
.leaf (.basic (.side 17 5 false (1))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.basic (.side 17 9 false (1))),
.leaf (.basic (.side 14 14 false (2))),
.leaf (.basic (.side 17 7 false (1))),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 4 19 true (-1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 4 19 true (-1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C3
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 20 5 false (-1))),
.leaf (.basic (.side 14 3 false (0))),
.leaf (.basic (.side 17 5 false (-1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 24 5 false (-1))),
.leaf (.basic (.side 18 5 false (2))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.basic (.side 14 9 false (0))),
.leaf (.basic (.side 14 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 9 false (0))),
.leaf (.basic (.side 24 5 false (-1))),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 10 16 false (3))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 13 4 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C4
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 24),
.leaf (.last (5,false) 39),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 12 4 true (1))),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C5
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 19 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C6
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C7
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 14 13 false (1))),
.leaf (.basic (.side 15 3 false (1))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.last (4,true) 19),
.leaf (.basic (.side 14 17 false (1))),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 14 6 false (1))),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 14 7 false (1))),
.leaf (.basic (.side 14 9 false (1))),
.leaf (.basic (.side 14 5 false (1))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 14 9 false (1))),
.leaf (.basic (.side 14 17 false (1))),
.leaf (.basic (.side 14 7 false (1))),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 14 7 false (1))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 13 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C8
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C9
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 16 18 false (0))),
.leaf (.basic (.side 18 3 false (0))),
.leaf (.basic (.side 16 16 false (0))),
.leaf (.last (4,true) 22),
.leaf (.basic (.side 16 22 false (0))),
.leaf (.basic (.side 40 39 true (0))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.basic (.side 40 39 true (0))),
.leaf (.basic (.side 16 11 false (0))),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.basic (.side 16 9 false (0))),
.leaf (.basic (.side 16 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 9 false (0))),
.leaf (.basic (.side 16 22 false (0))),
.leaf (.basic (.side 16 7 false (0))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 14 13 false (0))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 13 8 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C10
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 27)),
.leaf (.basic (.side 15 14 false (2))),
.leaf (.basic (.side 25 3 false (1))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.last (4,true) 29),
.leaf (.basic (.side 14 18 false (2))),
.leaf (.basic (.side 4 27 true (-1))),
.leaf (.basic (.side 22 6 false (1))),
.leaf (.basic (.side 4 27 true (-1))),
.leaf (.basic (.side 23 11 false (1))),
.leaf (.basic (.side 21 7 false (1))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 23 5 false (1))),
.leaf (.basic (.side 21 11 false (1))),
.leaf (.basic (.side 21 9 false (1))),
.leaf (.basic (.side 16 18 false (2))),
.leaf (.basic (.side 23 7 false (1))),
.leaf (.basic (.side 26 2 false (0))),
.leaf (.last (4,true) 28),
.leaf (.basic (.side 26 2 false (0))),
.leaf (.last (4,true) 28),
.leaf (.basic (.side 27 1 false (-1))),
.leaf (.basic (.side 46 11 true (2))),
.leaf (.basic (.side 27 1 false (-1))),
.leaf (.basic (.side 46 11 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C11
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 16 16 false (0))),
.leaf (.basic (.side 18 3 false (0))),
.leaf (.basic (.side 16 14 false (0))),
.leaf (.last (4,true) 22),
.leaf (.basic (.side 16 20 false (0))),
.leaf (.basic (.side 16 65 true (-2))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.basic (.side 16 65 true (-2))),
.leaf (.basic (.side 16 11 false (0))),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.basic (.side 16 9 false (0))),
.leaf (.basic (.side 16 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 9 false (0))),
.leaf (.basic (.side 16 20 false (0))),
.leaf (.basic (.side 16 7 false (0))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 13 8 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C12
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 23)),
.leaf (.basic (.side 14 12 false (2))),
.leaf (.basic (.side 21 3 false (1))),
.leaf (.basic (.side 15 10 false (2))),
.leaf (.last (4,true) 25),
.leaf (.basic (.side 14 16 false (2))),
.leaf (.basic (.side 4 23 true (-1))),
.leaf (.basic (.side 19 6 false (1))),
.leaf (.basic (.side 4 23 true (-1))),
.leaf (.basic (.side 19 11 false (1))),
.leaf (.basic (.side 19 7 false (1))),
.leaf (.basic (.side 19 9 false (1))),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.basic (.side 19 11 false (1))),
.leaf (.basic (.side 19 9 false (1))),
.leaf (.basic (.side 14 16 false (2))),
.leaf (.basic (.side 19 7 false (1))),
.leaf (.basic (.side 22 2 false (0))),
.leaf (.last (4,true) 24),
.leaf (.basic (.side 22 2 false (0))),
.leaf (.last (4,true) 24),
.leaf (.basic (.side 23 1 false (-1))),
.leaf (.basic (.side 50 28 true (1))),
.leaf (.basic (.side 23 1 false (-1))),
.leaf (.basic (.side 2 23 false (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C13
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.basic (.side 14 18 false (1))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 14 16 false (1))),
.leaf (.last (4,true) 24),
.leaf (.basic (.side 14 22 false (1))),
.leaf (.basic (.side 14 17 false (2))),
.leaf (.basic (.side 17 6 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,46,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.basic (.side 18 11 false (0))),
.leaf (.basic (.side 16 7 false (0))),
.leaf (.basic (.side 18 9 false (0))),
.leaf (.basic (.side 18 5 false (0))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 14 9 false (1))),
.leaf (.basic (.side 14 22 false (1))),
.leaf (.basic (.side 18 7 false (0))),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.last (4,true) 23),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.last (4,true) 23),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 13 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C14
def codes : List Nat := [21,6,22,8,11,15,16,23,19,0,0,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 31)),
.leaf (.basic (.side 17 16 false (2))),
.leaf (.basic (.side 29 3 false (1))),
.leaf (.basic (.side 19 14 false (2))),
.leaf (.last (4,true) 33),
.leaf (.basic (.side 14 20 false (3))),
.leaf (.basic (.side 0 65 true (-1))),
.leaf (.basic (.side 26 6 false (1))),
.leaf (.basic (.side 0 65 true (-1))),
.leaf (.basic (.side 27 11 false (1))),
.leaf (.basic (.side 25 7 false (1))),
.leaf (.basic (.side 27 9 false (1))),
.leaf (.basic (.side 27 5 false (1))),
.leaf (.basic (.side 23 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 18 20 false (2))),
.leaf (.basic (.side 27 7 false (1))),
.leaf (.basic (.side 30 2 false (0))),
.leaf (.last (4,true) 32),
.leaf (.basic (.side 30 2 false (0))),
.leaf (.last (4,true) 32),
.leaf (.basic (.side 31 1 false (-1))),
.leaf (.basic (.side 9 31 true (-1))),
.leaf (.basic (.side 31 1 false (-1))),
.leaf (.basic (.side 9 31 true (-1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C23.C14
