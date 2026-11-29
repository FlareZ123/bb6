import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 14))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 58 false (6))),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 26),
.leaf (.last (4,false) 25),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 8 16 true (1))),
.leaf (.basic (.side 16 16 false (1))),
.leaf (.basic (.side 8 8 true (1))),
.leaf (.basic (.side 16 22 false (0))),
.leaf (.basic (.side 8 19 true (1))),
.leaf (.basic (.side 16 20 false (0))),
.leaf (.basic (.side 8 19 true (1))),
.leaf (.basic (.side 16 21 false (1))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 16 20 false (2))),
.leaf (.basic (.side 17 18 false (1))),
.leaf (.last (4,false) 29),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 29),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 34),
.leaf (.basic (.side 8 12 true (1))),
.leaf (.basic (.side 16 12 false (1))),
.leaf (.basic (.side 12 4 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 25),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 2 23 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 2 21 true (2))),
.leaf (.basic (.side 17 13 false (1))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[8,16,8,8,8,1,64],112⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[12,16,8,8,8,24,64],112⟩),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 16 7 false (1))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 10 12 true (1))),
.leaf (.basic (.side 16 14 false (1))),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[8,16,8,8,8,24,64],112⟩),
.leaf (.basic (.side 19 15 false (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[8,16,8,8,8,24,64],112⟩),
.leaf (.basic (.side 17 13 false (2))),
.leaf (.basic (.side 16 19 false (1))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.last (4,false) 27),
.leaf (.basic (.side 16 11 false (2))),
.leaf (.last (4,false) 27),
.leaf (.basic (.side 16 9 false (2))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 10 8 true (1))),
.leaf (.basic (.side 16 10 false (1))),
.leaf (.basic (.side 14 2 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 19 false (4))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 16 9 false (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 10 6 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 2 23 true (2))),
.leaf (.basic (.side 23 9 false (1))),
.leaf (.basic (.side 2 21 true (2))),
.leaf (.basic (.side 27 11 false (1))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 8 10 true (1))),
.leaf (.last (0,true) 17),
.leaf (.basic (.side 10 8 true (1))),
.leaf (.last (0,true) 17),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 20 3 true (4))),
.leaf (.basic (.side 0 22 true (0))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 20 7 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 21)),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.basic (.side 20 3 true (4))),
.leaf (.basic (.side 0 22 true (0))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[64,16,8,8,8,8,64],112⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 7 8 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[64,16,8,8,8,8,64],112⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 6 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 17 12 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,0,19,24,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C20.C14
