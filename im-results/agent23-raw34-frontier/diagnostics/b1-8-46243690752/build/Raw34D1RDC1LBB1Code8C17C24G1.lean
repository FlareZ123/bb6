import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C15
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,17,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C16
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,23,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C17
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 23 true (-1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 25 true (0))),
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
.leaf (.basic (.side 16 3 false (0))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 18),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 13 2 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C18
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,12,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 19 2 true (3))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.basic (.side 15 2 true (3))),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.basic (.side 15 2 true (3))),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.basic (.side 13 2 true (3))),
.leaf (.basic (.side 15 2 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C19
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,18,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 61 12 false (-1))),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.basic (.side 25 10 false (1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 20 7 false (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,2048,4096,128,256,8,512,2048,512,4096],[512,1,512,512,512,4096,512,1,512,512,512,4096,4096],4128⟩),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,2048,4096,128,256,8,512,2048,512,4096],[512,1,512,512,512,4096,512,1,512,512,512,4096,4096],4128⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.basic (.side 15 4 true (3))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 15 4 true (3))),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C20
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 25 true (-1))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 17 2 true (3))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 18 2 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 19 2 true (-1))),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 15 2 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C21
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,7,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 25 true (0))),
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
.leaf (.last (4,true) 15),
.leaf (.basic (.side 16 3 true (4))),
.leaf (.last (4,true) 15),
.leaf (.basic (.side 16 3 true (4))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C22
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,13,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 20 1 true (4))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.basic (.side 16 1 true (4))),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C23
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,19,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 20 7 false (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,6,32,64],[16,6,2,6,64,4,64],64⟩),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,6,32,64],[16,6,2,6,64,4,64],64⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C24
def codes : List Nat := [21,6,22,8,11,15,16,23,25,0,25,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 18 1 true (4))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 19 1 true (3))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.last (4,true) 15),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.last (4,true) 15),
.leaf (.basic (.side 16 1 true (6))),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5])),
.leaf (.basic (.closed 13 [5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C17.C24.C24
