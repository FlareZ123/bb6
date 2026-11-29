import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C0
def codes : List Nat := [21,19,22,8,11,15,16,23,0,1,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C1
def codes : List Nat := [21,19,22,8,11,15,16,23,0,2,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 4 15 false (4))),
.leaf (.last (5,true) 55),
.leaf (.last (5,true) 40),
.leaf (.last (5,true) 43),
.leaf (.last (5,true) 73),
.leaf (.basic (.side 14 6 true (-2))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 9 33 true (-2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.last (5,true) 53),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.last (5,true) 115),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.last (5,true) 66),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 15 2 true (-2))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 4 17 false (4)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C2
def codes : List Nat := [21,19,22,8,11,15,16,23,0,8,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C3
def codes : List Nat := [21,19,22,8,11,15,16,23,0,14,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.last (5,true) 29),
.leaf (.basic (.side 17 37 true (-2))),
.leaf (.basic (.side 17 37 true (-3))),
.leaf (.basic (.side 10 8 false (3))),
.leaf (.basic (.side 44 37 true (0))),
.leaf (.basic (.side 14 6 true (-2))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 20 37 true (-3))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 9 23 true (-2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 11 26 false (5))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 42 37 true (0))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 19 37 true (-2))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 15 2 true (-2))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.basic (.side 17 37 true (-3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C4
def codes : List Nat := [21,19,22,8,11,15,16,23,0,20,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 21 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C5
def codes : List Nat := [21,19,22,8,11,15,16,23,0,3,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 17 13 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C6
def codes : List Nat := [21,19,22,8,11,15,16,23,0,9,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 4 21 false (4))),
.leaf (.basic (.side 0 33 true (0))),
.leaf (.basic (.side 20 61 true (-3))),
.leaf (.basic (.side 0 33 true (0))),
.leaf (.basic (.side 23 19 true (0))),
.leaf (.basic (.side 14 6 true (1))),
.leaf (.basic (.side 20 6 false (1))),
.leaf (.basic (.side 8 12 true (1))),
.leaf (.basic (.side 20 12 false (0))),
.leaf (.basic (.side 15 9 true (1))),
.leaf (.basic (.side 20 10 false (0))),
.leaf (.basic (.side 15 9 true (1))),
.leaf (.basic (.side 20 11 false (1))),
.leaf (.basic (.side 9 17 true (1))),
.leaf (.basic (.side 20 10 false (2))),
.leaf (.basic (.side 21 8 false (1))),
.leaf (.basic (.side 15 11 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.basic (.side 32 1 false (2))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 18 2 true (1))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 12 8 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C7
def codes : List Nat := [21,19,22,8,11,15,16,23,0,15,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 4 16 false (4))),
.leaf (.far 1 true ⟨0,[0,0],[18,18,18,4,18,16,64],[32,18,2,18,2,64,64],64⟩),
.leaf (.far 5 true ⟨0,[0,1,2,2,3,1,4,1,4,4],[65664,65664,4259968,256,64,16,131200,65536,4259968,16384,4096,65536,128,4259968,64,256,64,4194304,65664,131072,4259968,256,64,268435456,1933770944,1933770944,1933770944,67108864,16777216,268435456,1073741824],[2048,65600,128,8192,128,1073741824,131072,65536,8192,4259840,8192,1073741824,2048,4259840,128,128,128,1073741824,2048,65536,128,8192,128,1073741824,536870912,1933770944,33554432,1933779136,33554432,1073741824,1073741824],2139095040⟩),
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,64,128,128,256,8,1,64,128,4096],[1,1,1,512,1,4096,4096,1,1,512,1,4096,4096],4096⟩),
.leaf (.basic (.side 14 26 false (2))),
.leaf (.basic (.side 14 6 true (-1))),
.leaf (.basic (.side 14 6 false (1))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 9 25 true (-1))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 14 16 false (2))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[18,18,18,4,18,16,64],[32,18,2,18,2,64,64],64⟩),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 14 8 false (1))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 14 8 true (-1))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.basic (.side 16 2 true (-1))),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.basic (.side 14 8 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C8
def codes : List Nat := [21,19,22,8,11,15,16,23,0,21,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 6 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C9
def codes : List Nat := [21,19,22,8,11,15,16,23,0,4,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 4 19 false (4))),
.leaf (.basic (.side 38 17 false (1))),
.leaf (.basic (.side 40 31 false (1))),
.leaf (.basic (.side 2 28 false (4))),
.leaf (.basic (.side 75 33 false (-1))),
.leaf (.basic (.side 15 6 true (-2))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.basic (.side 14 18 false (0))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 9 37 true (-2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 4 162 false (4))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 9 143 false (5))),
.leaf (.basic (.side 16 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 9 49 true (-2))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 16 7 false (0))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 19 2 true (-2))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 14 14 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C10
def codes : List Nat := [21,19,22,8,11,15,16,23,0,10,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (5,true) 35),
.leaf (.basic (.side 18 15 true (2))),
.leaf (.basic (.side 18 17 true (1))),
.leaf (.basic (.side 18 15 true (2))),
.leaf (.basic (.side 9 22 true (1))),
.leaf (.basic (.side 18 6 true (2))),
.leaf (.basic (.side 33 6 false (2))),
.leaf (.basic (.side 8 15 true (1))),
.leaf (.basic (.side 9 32 true (0))),
.leaf (.basic (.side 14 9 true (2))),
.leaf (.basic (.side 9 30 true (0))),
.leaf (.basic (.side 14 9 true (2))),
.leaf (.basic (.side 23 11 false (1))),
.leaf (.basic (.side 9 20 true (1))),
.leaf (.basic (.side 26 10 false (0))),
.leaf (.basic (.side 9 28 true (0))),
.leaf (.basic (.side 36 1 false (0))),
.leaf (.basic (.side 18 23 true (2))),
.leaf (.basic (.side 31 1 false (-1))),
.leaf (.basic (.side 18 19 true (2))),
.leaf (.basic (.side 35 2 false (1))),
.leaf (.basic (.side 21 2 true (2))),
.leaf (.basic (.side 33 2 false (1))),
.leaf (.basic (.side 12 11 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C11
def codes : List Nat := [21,19,22,8,11,15,16,23,0,16,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.last (5,true) 33),
.leaf (.basic (.side 14 15 false (1))),
.leaf (.basic (.side 14 27 false (1))),
.leaf (.basic (.side 10 12 false (3))),
.leaf (.basic (.side 126 38 false (-5))),
.leaf (.basic (.side 15 6 true (-2))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.basic (.side 14 16 false (0))),
.leaf (.basic (.side 14 12 false (0))),
.leaf (.basic (.side 9 27 true (-2))),
.leaf (.basic (.side 14 10 false (0))),
.leaf (.basic (.side 7 34 false (5))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.basic (.side 9 48 false (5))),
.leaf (.basic (.side 16 10 false (0))),
.leaf (.basic (.side 14 8 false (0))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 9 31 true (-2))),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 16 7 false (0))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 19 2 true (-2))),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.basic (.side 14 12 false (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C12
def codes : List Nat := [21,19,22,8,11,15,16,23,0,22,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 4 24 true (1))),
.leaf (.last (5,true) 24),
.leaf (.basic (.side 4 24 true (1))),
.leaf (.basic (.side 8 17 true (1))),
.leaf (.basic (.side 18 6 true (2))),
.leaf (.basic (.side 9 34 true (0))),
.leaf (.basic (.side 8 15 true (1))),
.leaf (.basic (.side 23 12 false (1))),
.leaf (.basic (.side 14 9 true (2))),
.leaf (.basic (.side 23 10 false (1))),
.leaf (.basic (.side 14 9 true (2))),
.leaf (.basic (.side 25 11 false (1))),
.leaf (.basic (.side 9 20 true (1))),
.leaf (.basic (.side 9 28 true (0))),
.leaf (.basic (.side 9 26 true (0))),
.leaf (.basic (.side 9 22 true (1))),
.leaf (.basic (.side 2 30 true (1))),
.leaf (.basic (.side 9 36 true (0))),
.leaf (.basic (.side 4 26 true (1))),
.leaf (.last (5,true) 23),
.leaf (.basic (.side 21 2 true (2))),
.leaf (.last (5,true) 23),
.leaf (.basic (.side 12 11 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C13
def codes : List Nat := [21,19,22,8,11,15,16,23,0,5,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.last (5,true) 35),
.leaf (.basic (.side 14 16 false (1))),
.leaf (.basic (.side 15 15 false (1))),
.leaf (.basic (.side 10 14 false (3))),
.leaf (.basic (.side 15 21 false (2))),
.leaf (.basic (.side 17 6 true (-2))),
.leaf (.basic (.side 17 6 false (0))),
.leaf (.basic (.side 14 17 false (1))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 9 29 true (-2))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.basic (.side 5 38 false (5))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.basic (.side 14 22 false (2))),
.leaf (.basic (.side 18 10 false (0))),
.leaf (.basic (.side 15 8 false (1))),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 14 13 false (1))),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 18 9 false (0))),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.basic (.side 21 2 true (-2))),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.basic (.side 14 13 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C14
def codes : List Nat := [21,19,22,8,11,15,16,23,0,11,6,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 11 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C23.C17.C14
