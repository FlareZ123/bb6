import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C15
def codes : List Nat := [21,19,22,8,11,15,16,23,0,17,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C16
def codes : List Nat := [21,19,22,8,11,15,16,23,0,23,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C17
def codes : List Nat := [21,19,22,8,11,15,16,23,0,6,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 false (4))),
.leaf (.basic (.side 0 43 true (-1))),
.leaf (.last (5,true) 36),
.leaf (.basic (.side 41 19 false (3))),
.leaf (.basic (.side 14 16 false (2))),
.leaf (.basic (.side 42 28 true (1))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 1 17 false (4))),
.leaf (.basic (.side 15 14 false (1))),
.leaf (.basic (.side 38 29 true (0))),
.leaf (.basic (.side 15 12 false (1))),
.leaf (.basic (.side 14 15 false (2))),
.leaf (.basic (.side 15 13 false (1))),
.leaf (.basic (.side 15 13 false (1))),
.leaf (.basic (.side 15 12 false (1))),
.leaf (.basic (.side 15 10 false (1))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.last (5,true) 20),
.leaf (.last (5,true) 22),
.leaf (.basic (.side 15 4 false (1))),
.leaf (.last (5,true) 22)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C18
def codes : List Nat := [21,19,22,8,11,15,16,23,0,12,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 14 7 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 4 12 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 6 10 true (2))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.basic (.side 14 3 true (4))),
.leaf (.basic (.side 15 2 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C19
def codes : List Nat := [21,19,22,8,11,15,16,23,0,18,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 14 10 false (2))),
.leaf (.basic (.side 15 5 false (1))),
.leaf (.basic (.side 14 8 false (2))),
.leaf (.last (5,true) 19),
.leaf (.far 1 true ⟨0,[0,0],[18,18,18,4,2,18,64],[32,18,2,18,16,64,64],64⟩),
.leaf (.basic (.side 15 6 true (-1))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 14 7 false (2))),
.leaf (.far 1 true ⟨0,[0,0],[22,22,22,4,4,18,64],[32,22,2,22,16,64,64],64⟩),
.leaf (.basic (.side 15 9 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[22,22,22,4,4,18,64],[32,22,2,22,16,64,64],64⟩),
.leaf (.basic (.side 15 7 false (1))),
.leaf (.basic (.side 15 13 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[16,16,16,4,16,16,64],[32,16,2,18,16,64,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[30,30,30,4,8,30,64],[32,30,2,30,16,64,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[18,18,18,4,18,18,64],[32,18,2,18,16,64,64],64⟩),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.last (5,true) 20),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 15 4 false (1))),
.leaf (.last (5,true) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C20
def codes : List Nat := [21,19,22,8,11,15,16,23,0,24,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 14 5 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 14 6 true (3))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 2 true (5))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 15 2 true (5)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C21
def codes : List Nat := [21,19,22,8,11,15,16,23,0,7,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 29 false (4))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,4096,1024,128,256,8,1,4096,1024,4096],[128,1,128,512,4096,1,128,1,128,512,128,1,4096],7216⟩),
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
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.last (4,false) 19)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C22
def codes : List Nat := [21,19,22,8,11,15,16,23,0,13,24,0]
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
.leaf (.last (4,false) 22),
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
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C23
def codes : List Nat := [21,19,22,8,11,15,16,23,0,19,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 16 12 false (1))),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.basic (.side 16 10 false (1))),
.leaf (.basic (.side 14 2 true (2))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 20 7 false (1))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[8,1,8,8,8,8,64],112⟩),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,16,64],[8,1,8,8,8,8,64],112⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.last (4,false) 18),
.leaf (.last (4,false) 18),
.leaf (.basic (.side 16 3 false (0))),
.leaf (.last (4,false) 18)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C24
def codes : List Nat := [21,19,22,8,11,15,16,23,0,25,24,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (4,false) 29),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 16 14 false (2))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (4,false) 20),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 13 2 true (3))),
.leaf (.last (4,false) 15),
.leaf (.last (4,false) 20),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 16 5 false (2))),
.leaf (.last (4,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C20.C24
