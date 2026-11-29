import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C0
def codes : List Nat := [21,7,22,8,11,15,16,23,0,1,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C1
def codes : List Nat := [21,7,22,8,11,15,16,23,0,2,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 36 false (4))),
.leaf (.last (5,true) 32),
.leaf (.basic (.side 0 59 false (4))),
.leaf (.basic (.side 44 24 true (2))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 1 16 false (4))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 65 11 true (3))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 67 11 true (3))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 0 23 true (-2))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 15 2 true (-2))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 0 19 false (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C2
def codes : List Nat := [21,7,22,8,11,15,16,23,0,8,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C3
def codes : List Nat := [21,7,22,8,11,15,16,23,0,14,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.last (5,true) 31),
.leaf (.last (5,true) 66),
.leaf (.last (5,true) 42),
.leaf (.basic (.side 8 10 false (3))),
.leaf (.basic (.side 36 40 true (-3))),
.leaf (.basic (.side 11 40 false (5))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 4 14 false (4))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 66 63 true (-1))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.last (5,true) 80),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 53 46 true (0))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.last (5,true) 21),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 15 2 true (-2))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (5,true) 46)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C4
def codes : List Nat := [21,7,22,8,11,15,16,23,0,20,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C5
def codes : List Nat := [21,7,22,8,11,15,16,23,0,3,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 13 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C6
def codes : List Nat := [21,7,22,8,11,15,16,23,0,9,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 11 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C7
def codes : List Nat := [21,7,22,8,11,15,16,23,0,15,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.basic (.side 0 48 true (-1))),
.leaf (.last (5,true) 34),
.leaf (.basic (.side 38 24 false (3))),
.leaf (.basic (.side 14 19 false (1))),
.leaf (.basic (.side 14 19 false (3))),
.leaf (.basic (.side 14 6 false (1))),
.leaf (.basic (.side 1 17 false (4))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 14 41 true (-1))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 14 18 false (2))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 14 8 false (1))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 28 1 true (2))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 34 1 true (-2))),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.basic (.side 16 2 true (-1))),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.basic (.side 14 8 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C8
def codes : List Nat := [21,7,22,8,11,15,16,23,0,21,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 11 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C9
def codes : List Nat := [21,7,22,8,11,15,16,23,0,4,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 0 21 false (4))),
.leaf (.basic (.side 0 21 false (4))),
.leaf (.basic (.side 37 33 false (-1))),
.leaf (.basic (.side 16 19 false (3))),
.leaf (.basic (.side 14 25 false (0))),
.leaf (.basic (.side 24 23 false (2))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.basic (.side 1 20 false (4))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 39 35 true (-1))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 2 66 false (4))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 16 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 23 15 true (1))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 31 20 false (1))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 19 2 true (-2))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 14 14 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C10
def codes : List Nat := [21,7,22,8,11,15,16,23,0,10,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 24)),
.leaf (.last (5,true) 39),
.leaf (.basic (.side 20 19 true (2))),
.leaf (.basic (.side 20 21 true (1))),
.leaf (.basic (.side 20 19 true (2))),
.leaf (.basic (.side 9 36 true (1))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 37 6 false (2))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 43 12 false (3))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 41 10 false (3))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 25 11 false (1))),
.leaf (.basic (.side 9 46 true (0))),
.leaf (.basic (.side 28 10 false (0))),
.leaf (.basic (.side 39 8 false (3))),
.leaf (.basic (.side 38 1 false (0))),
.leaf (.basic (.side 20 15 true (2))),
.leaf (.basic (.side 33 1 false (-1))),
.leaf (.basic (.side 20 15 true (2))),
.leaf (.basic (.side 37 2 false (1))),
.leaf (.basic (.side 23 2 true (2))),
.leaf (.basic (.side 35 2 false (1))),
.leaf (.basic (.side 12 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C11
def codes : List Nat := [21,7,22,8,11,15,16,23,0,16,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.last (5,true) 35),
.leaf (.basic (.side 14 17 false (1))),
.leaf (.basic (.side 14 29 false (1))),
.leaf (.basic (.side 8 14 false (3))),
.leaf (.basic (.side 14 23 false (0))),
.leaf (.basic (.side 14 21 false (2))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.basic (.side 4 18 false (4))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 27 33 true (-1))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 16 49 false (5))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 16 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 54 13 true (2))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 14 18 false (1))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 19 2 true (-2))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 14 12 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C12
def codes : List Nat := [21,7,22,8,11,15,16,23,0,22,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 24)),
.leaf (.last (5,true) 26),
.leaf (.basic (.side 2 30 true (1))),
.leaf (.last (5,true) 26),
.leaf (.basic (.side 2 30 true (1))),
.leaf (.basic (.side 4 24 true (1))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 52 6 false (1))),
.leaf (.basic (.side 4 22 true (1))),
.leaf (.basic (.side 25 12 false (1))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 25 10 false (1))),
.leaf (.basic (.side 14 11 true (2))),
.leaf (.basic (.side 27 11 false (1))),
.leaf (.basic (.side 9 34 true (1))),
.leaf (.basic (.side 44 10 false (2))),
.leaf (.basic (.side 43 8 false (1))),
.leaf (.basic (.side 9 36 true (1))),
.leaf (.basic (.side 2 26 true (1))),
.leaf (.basic (.side 59 1 false (-1))),
.leaf (.basic (.side 2 26 true (1))),
.leaf (.last (5,true) 25),
.leaf (.basic (.side 23 2 true (2))),
.leaf (.last (5,true) 25),
.leaf (.basic (.side 12 13 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C13
def codes : List Nat := [21,7,22,8,11,15,16,23,0,5,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (5,true) 37),
.leaf (.basic (.side 14 18 false (1))),
.leaf (.basic (.side 15 17 false (1))),
.leaf (.basic (.side 8 16 false (3))),
.leaf (.basic (.side 14 24 false (1))),
.leaf (.basic (.side 14 22 false (2))),
.leaf (.basic (.side 17 6 false (0))),
.leaf (.basic (.side 4 20 false (4))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 14 45 true (-2))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 14 51 false (5))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 18 10 false (0))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 14 14 true (-2))),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 14 21 false (1))),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.basic (.side 21 2 true (-2))),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.basic (.side 14 13 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C14
def codes : List Nat := [21,7,22,8,11,15,16,23,0,11,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 35)),
.leaf (.last (5,true) 74),
.leaf (.basic (.side 19 18 true (-1))),
.leaf (.basic (.side 33 23 false (2))),
.leaf (.basic (.side 8 29 false (3))),
.leaf (.basic (.side 14 24 false (3))),
.leaf (.basic (.side 42 32 true (1))),
.leaf (.basic (.side 30 6 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[16,16,16,4,16,16,64],[32,16,2,18,16,64,64],64⟩),
.leaf (.basic (.side 25 12 false (2))),
.leaf (.basic (.side 9 35 true (-1))),
.leaf (.basic (.side 26 10 false (2))),
.leaf (.basic (.side 9 35 true (-1))),
.leaf (.basic (.side 25 11 false (2))),
.leaf (.basic (.side 25 11 false (2))),
.leaf (.basic (.side 31 10 false (1))),
.leaf (.basic (.side 28 8 false (2))),
.leaf (.basic (.side 35 1 false (-1))),
.leaf (.basic (.side 42 14 true (2))),
.leaf (.basic (.side 35 1 false (-1))),
.leaf (.far 1 true ⟨0,[0,0],[16,16,16,4,16,16,64],[32,16,2,18,16,64,64],64⟩),
.leaf (.basic (.side 34 2 false (0))),
.leaf (.basic (.side 34 2 true (-1))),
.leaf (.basic (.side 34 2 false (0))),
.leaf (.basic (.side 23 13 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C21.C17.C14
