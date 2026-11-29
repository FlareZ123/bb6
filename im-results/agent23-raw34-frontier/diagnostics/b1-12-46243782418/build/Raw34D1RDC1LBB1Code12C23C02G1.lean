import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C15
def codes : List Nat := [21,17,22,12,11,15,16,23,0,19,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,4096,1,128,256,8,512,4096,1,4096],[512,16,512,512,512,4096,512,16,512,512,4096,4096,4096],5136⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C16
def codes : List Nat := [21,23,22,12,11,15,16,23,0,19,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C17
def codes : List Nat := [21,6,22,12,11,15,16,23,0,19,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 20 false (4))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.last (5,true) 34),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 16 13 true (1))),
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
.leaf (.last (5,true) 16),
.leaf (.basic (.side 19 1 true (3))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 17),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (5,true) 15),
.leaf (.basic (.side 0 19 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C18
def codes : List Nat := [21,12,22,12,11,15,16,23,0,19,8,0]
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
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 6 12 true (2))),
.leaf (.last (5,true) 22),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.last (5,true) 22),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C19
def codes : List Nat := [21,18,22,12,11,15,16,23,0,19,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 18 10 false (0))),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.basic (.side 18 8 false (0))),
.leaf (.last (5,true) 17),
.leaf (.basic (.side 16 11 true (1))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 20 7 false (1))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,4,6,64],[16,6,2,6,32,64,64],64⟩),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,4,6,64],[16,6,2,6,32,64,64],64⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15),
.leaf (.last (5,true) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C20
def codes : List Nat := [21,24,22,12,11,15,16,23,0,19,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (4,false) 23),
.leaf (.last (4,false) 17),
.leaf (.last (4,false) 21),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.last (4,false) 17),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.last (4,false) 23),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.last (4,false) 21),
.leaf (.basic (.side 17 13 false (2))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.far 2 false ⟨0,[0,1,0,0],[128,256,8,520,4096,1,2,4,8,520,4096,1,4096],[1024,16,1536,512,1536,520,16,16,1536,8,520,8,4096],5136⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,false) 16),
.leaf (.last (4,false) 19),
.leaf (.last (4,false) 16),
.leaf (.basic (.side 14 2 true (3))),
.leaf (.last (4,false) 19),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.basic (.side 0 18 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C21
def codes : List Nat := [21,7,22,12,11,15,16,23,0,19,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 15 3 true (3))),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 4 14 true (2))),
.leaf (.basic (.side 2 16 true (2))),
.leaf (.basic (.side 6 12 true (2))),
.leaf (.basic (.side 3 15 true (2))),
.leaf (.basic (.side 0 33 true (0))),
.leaf (.basic (.side 6 12 true (2))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 0 29 true (0))),
.leaf (.basic (.side 17 1 true (5))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 19 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C22
def codes : List Nat := [21,13,22,12,11,15,16,23,0,19,8,0]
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
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 11 true (2))),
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
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C23
def codes : List Nat := [21,19,22,12,11,15,16,23,0,19,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C24
def codes : List Nat := [21,25,22,12,11,15,16,23,0,19,8,0]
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
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 5 10 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 0 19 true (0))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.last (4,false) 15),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.basic (.side 0 16 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C23.C2.C24
