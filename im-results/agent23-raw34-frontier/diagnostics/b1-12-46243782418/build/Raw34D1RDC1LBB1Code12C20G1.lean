import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C15
def codes : List Nat := [21,0,22,12,11,15,16,23,17,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C16
def codes : List Nat := [21,0,22,12,11,15,16,23,23,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C16
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C17
def codes : List Nat := [21,0,22,12,11,15,16,23,6,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C17
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C18
def codes : List Nat := [21,0,22,12,11,15,16,23,12,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C18
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C19
def codes : List Nat := [21,0,22,12,11,15,16,23,18,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C19
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C20
def codes : List Nat := [21,0,22,12,11,15,16,23,24,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.closed 1 [1,2,3,4]))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C20
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C22
def codes : List Nat := [21,0,22,12,11,15,16,23,13,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,46,47,73,74,100],
.leaf (.basic (.halt 14)),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 13 4 true (5))),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 12 6 true (4))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 4 11 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 11 8 true (3))),
.leaf (.basic (.side 6 9 true (2))),
.leaf (.basic (.side 13 2 true (5))),
.leaf (.basic (.side 13 2 true (5))),
.split (5,true) [21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.basic (.side 13 6 true (5))),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 13 2 true (5))),
.split (5,true) [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72],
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 14 1 true (6))),
.split (5,true) [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99],
.leaf (.basic (.halt 16)),
.leaf (.last (0,true) 17),
.leaf (.last (0,true) 17),
.leaf (.last (0,true) 17),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 14 1 true (6)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C22
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C24
def codes : List Nat := [21,0,22,12,11,15,16,23,25,24,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,28,29,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,98,99,125],
.leaf (.basic (.halt 14)),
.split (0,true) [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 0 18 true (0))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 10 9 true (2))),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.basic (.side 1 19 true (1))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 12 5 true (4))),
.leaf (.basic (.side 1 15 true (1))),
.leaf (.basic (.side 16 8 true (3))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 2 14 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 3 13 true (2))),
.leaf (.basic (.side 9 10 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 12 4 true (4))),
.leaf (.basic (.side 13 3 true (5))),
.leaf (.basic (.side 11 5 true (3))),
.leaf (.basic (.side 13 3 true (5))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 14 2 true (5))),
.leaf (.basic (.side 0 15 true (0))),
.split (0,true) [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54],
.leaf (.basic (.halt 15)),
.leaf (.basic (.side 9 17 true (2))),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,24,32,16,64],[16,16,16,8,16,64,64],64⟩),
.leaf (.basic (.side 0 17 true (0))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 13 4 true (5))),
.leaf (.basic (.side 10 6 true (2))),
.leaf (.basic (.side 13 4 true (5))),
.leaf (.last (5,true) 20),
.leaf (.basic (.side 12 8 true (4))),
.leaf (.basic (.side 11 8 true (3))),
.leaf (.basic (.side 12 6 true (4))),
.leaf (.basic (.side 11 10 true (3))),
.leaf (.basic (.side 5 11 true (2))),
.leaf (.basic (.side 9 11 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.last (5,true) 18),
.leaf (.basic (.side 12 4 true (4))),
.leaf (.basic (.side 11 6 true (3))),
.leaf (.basic (.side 12 4 true (4))),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.last (5,true) 16),
.leaf (.basic (.side 0 15 true (0))),
.leaf (.basic (.side 13 3 true (5))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 12 4 true (4))),
.leaf (.basic (.side 1 14 true (1))),
.leaf (.basic (.side 12 5 true (4))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 6 true (2))),
.leaf (.basic (.side 2 13 true (2))),
.leaf (.basic (.side 9 8 true (2))),
.leaf (.basic (.side 3 12 true (2))),
.leaf (.basic (.side 9 9 true (2))),
.leaf (.basic (.side 9 7 true (2))),
.leaf (.basic (.side 12 3 true (4))),
.leaf (.basic (.side 13 2 true (5))),
.leaf (.basic (.side 11 4 true (3))),
.leaf (.basic (.side 13 2 true (5))),
.split (5,true) [73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97],
.leaf (.basic (.halt 15)),
.leaf (.last (0,true) 16),
.leaf (.basic (.side 0 16 true (0))),
.leaf (.last (0,true) 16),
.leaf (.basic (.side 0 16 true (0))),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 14 1 true (6))),
.split (5,true) [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124],
.leaf (.basic (.halt 15)),
.leaf (.last (0,true) 16),
.leaf (.last (0,true) 16),
.leaf (.last (0,true) 16),
.leaf (.last (0,true) 16),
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
.leaf (.basic (.closed 1 [1,2,3,4,5])),
.leaf (.basic (.side 14 1 true (6)))]
theorem checked : checkWith nodes [] (compactCheck 431) 4 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 4 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C20.C24
