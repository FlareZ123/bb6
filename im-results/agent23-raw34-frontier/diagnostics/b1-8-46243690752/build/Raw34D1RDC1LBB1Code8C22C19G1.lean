import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C15
def codes : List Nat := [21,13,22,8,11,15,16,23,17,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 2 false ⟨0,[0,1,0,1],[128,256,8,512,512,4096,128,256,8,512,512,4096,4096],[32,1,32,512,4096,512,32,1,32,512,4096,4096,4096],6176⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C16
def codes : List Nat := [21,13,22,8,11,15,16,23,23,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C17
def codes : List Nat := [21,13,22,8,11,15,16,23,6,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 4 15 true (0))),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 4 13 true (1))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 42 1 false (2))),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.basic (.side 9 42 true (1))),
.leaf (.basic (.side 24 1 false (0))),
.leaf (.basic (.side 39 1 false (1))),
.leaf (.basic (.side 23 1 false (1))),
.leaf (.basic (.side 21 1 false (1))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.last (5,false) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C18
def codes : List Nat := [21,13,22,8,11,15,16,23,12,0,0,18]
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
.leaf (.last (5,false) 19),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C19
def codes : List Nat := [21,13,22,8,11,15,16,23,18,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 23 1 false (1))),
.leaf (.basic (.side 18 1 false (0))),
.leaf (.basic (.side 14 4 true (1))),
.leaf (.basic (.side 18 13 true (0))),
.leaf (.basic (.side 26 1 false (2))),
.leaf (.basic (.side 19 1 false (1))),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 31 1 false (1))),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.basic (.side 27 1 false (1))),
.leaf (.basic (.side 24 1 false (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 20 1 false (0))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 15 2 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C20
def codes : List Nat := [21,13,22,8,11,15,16,23,24,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 11 4 true (3))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.last (5,false) 20),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 5 10 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.closed 13 [4])),
.leaf (.basic (.side 19 3 false (1))),
.leaf (.last (5,false) 15),
.leaf (.basic (.side 19 3 false (1))),
.leaf (.last (5,false) 15)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C21
def codes : List Nat := [21,13,22,8,11,15,16,23,7,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 4 15 true (1))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.far 5 true ⟨0,[0,1,2,3,4,1,2,3,4,4],[1024,131072,64,256,32,64,132096,131136,64,1048576,131072,262144,132096,1073873920,1073873984,256,536870912,64,132096,64,1073873984,1048576,131072,262144,1879180288,1895957568,1895957568,67108864,536870912,16777216,1073741824],[132096,131072,128,524288,1073741824,1024,131072,131136,524288,64,1073741824,4194304,132096,131136,128,524288,1073741824,1024,131072,64,524288,1073873920,1073741824,4194304,1879180288,1627521088,33554432,1930036288,1073741824,268435456,1073741824],2133942784⟩),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 1 21 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 15 12 true (1))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 18 13 false (3))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 15 11 false (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 24 11 false (2))),
.leaf (.basic (.side 23 9 false (2))),
.leaf (.last (4,true) 15),
.leaf (.basic (.side 13 2 true (2))),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 17),
.leaf (.last (4,true) 16),
.leaf (.basic (.side 12 4 true (2))),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 17)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C21
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C22
def codes : List Nat := [21,13,22,8,11,15,16,23,13,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 12 2 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C23
def codes : List Nat := [21,13,22,8,11,15,16,23,19,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 8 10 true (1))),
.leaf (.basic (.side 11 4 true (2))),
.leaf (.basic (.side 18 10 false (0))),
.leaf (.last (4,true) 19),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 20 7 false (2))),
.leaf (.basic (.side 1 17 true (1))),
.leaf (.basic (.side 15 19 true (0))),
.leaf (.basic (.side 7 8 true (2))),
.leaf (.far 1 true ⟨0,[0,0],[6,6,6,4,32,4,64],[38,6,2,6,64,16,64],64⟩),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 15),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 16),
.leaf (.last (4,true) 16)]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C23
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C24
def codes : List Nat := [21,13,22,8,11,15,16,23,25,0,0,18]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 21),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 17),
.leaf (.basic (.side 4 13 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 8 8 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 9 13 true (2))),
.leaf (.last (5,false) 21),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 17 13 false (2))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,32,64,64],[32,1,32,8,8,8,64],112⟩),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (5,false) 17),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 12 4 true (3))),
.leaf (.last (5,false) 16),
.leaf (.basic (.side 14 2 true (3)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C22.C19.C24
