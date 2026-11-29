import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 17 false (4))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 15 7 false (1))),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 17),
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
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 17 3 false (0))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,false) 16),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 58 false (6))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 15 7 false (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 16 11 true (1))),
.leaf (.last (5,false) 22),
.leaf (.basic (.side 20 7 false (1))),
.leaf (.last (5,false) 22),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,2048,4096,128,256,8,512,2048,4096,4096],[512,16,512,512,512,16,512,16,512,512,512,512,4096],7216⟩),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,2048,4096,128,256,8,512,2048,4096,4096],[512,16,512,512,512,16,512,16,512,512,512,512,4096],7216⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.basic (.side 17 3 false (0))),
.leaf (.basic (.side 17 5 false (1))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 26),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 13 2 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 15 9 false (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 17 5 false (1))),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 17 5 false (1))),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (5,false) 15),
.leaf (.basic (.side 13 2 true (3))),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.last (0,true) 20),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.last (0,true) 17),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (0,true) 17),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 10 4 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.last (0,true) 17),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (0,true) 17),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.closed 1 [1,2,3,4,5]))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 19 7 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 19 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 19 7 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 17 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 23 9 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,25,18,0,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 5 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C19.C24.C14
