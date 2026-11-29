import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,1,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 18))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,2,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 23 false (5))),
.leaf (.basic (.side 15 5 true (3))),
.leaf (.basic (.side 10 17 false (5))),
.leaf (.basic (.side 15 5 true (3))),
.leaf (.basic (.side 20 13 false (3))),
.leaf (.basic (.side 13 9 true (3))),
.leaf (.basic (.side 34 9 false (2))),
.leaf (.basic (.side 13 9 true (3))),
.leaf (.basic (.side 30 29 false (2))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 31 13 false (3))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 35 15 false (3))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 10 17 true (2))),
.leaf (.basic (.side 10 15 true (2))),
.leaf (.basic (.side 21 18 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,32,1,64],[1,1,2,3,1,64,64],64⟩),
.leaf (.basic (.side 10 17 false (5))),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 13 11 true (3))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 18 2 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C2
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,8,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 15 5 true (3))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 13 9 true (3))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 4 16 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 10 15 true (2))),
.leaf (.basic (.side 6 14 true (2))),
.leaf (.last (5,true) 21),
.leaf (.basic (.side 17 3 true (4))),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 21),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.basic (.side 18 2 true (4))),
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C3
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,14,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 54 false (6))),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,32,1,64],[1,1,2,3,1,64,64],64⟩),
.leaf (.basic (.side 0 22 true (0))),
.leaf (.far 1 true ⟨0,[0,0],[3,3,3,4,32,1,64],[2,3,2,3,1,64,64],64⟩),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 10 13 true (2))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.far 1 true ⟨0,[0,0],[7,7,7,4,32,1,64],[4,7,2,7,1,64,64],64⟩),
.leaf (.basic (.side 7 13 true (2))),
.leaf (.basic (.side 10 17 true (1))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 10 19 true (1))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 16 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 21 16 false (1))),
.leaf (.basic (.side 11 9 true (2))),
.leaf (.far 4 true ⟨0,[0,1,2,2,3,2,3,1],[69632,69632,69632,256,2048,64,65536,65536,69632,16384,131072,4096,69632,69632,200704,16384,131072,4096,16846848,16846848,200704,256,2048,64,16777216],[1024,4096,128,8192,64,16777216,65536,65536,8192,69632,4096,16777216,65536,69632,8192,77824,4096,16777216,1024,4096,128,8192,64,16777216,16777216],17563648⟩),
.leaf (.basic (.side 19 2 true (3))),
.leaf (.last (5,true) 20),
.leaf (.last (5,true) 20),
.leaf (.last (5,true) 20),
.leaf (.last (5,true) 20)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C4
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,20,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (0,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 0 25 false (5))),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.far 1 true ⟨0,[0,0],[1,1,1,4,32,1,64],[1,1,2,3,1,64,64],64⟩),
.leaf (.basic (.side 0 20 true (0))),
.leaf (.basic (.side 16 4 true (4))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 13 7 true (3))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 13 8 true (3))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 2 18 true (2))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.basic (.side 3 17 true (2))),
.leaf (.basic (.side 9 14 true (2))),
.leaf (.basic (.side 9 12 true (2))),
.leaf (.basic (.side 23 11 false (1))),
.leaf (.basic (.side 17 3 true (4))),
.leaf (.far 4 true ⟨0,[0,1,2,2,3,2,3,1],[69632,69632,69632,256,2048,69632,65536,65536,69632,16384,131072,4096,69632,69632,200704,16384,131072,4096,16846848,16846848,200704,256,2048,16846848,16777216],[1024,4096,128,8192,64,16777216,65536,65536,8192,69632,4096,16777216,65536,69632,8192,77824,4096,16777216,1024,4096,128,8192,64,16777216,16777216],25952256⟩),
.leaf (.last (5,true) 21),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 0 21 true (0))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,3,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 1 true ⟨0,[0,0],[2,2,2,4,32,2,64],[64,2,2,2,1,64,64],64⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C6
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,9,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 16 3 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,15,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 10 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C8
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,21,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 16 3 true (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,4,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 33 9 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,10,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 9 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,16,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 10 13 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,22,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 7 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,5,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 10 15 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,19,14,11,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 5 14 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C3.C23.C14
