import Raw34D1RDC1LBB1Code8Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C0
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,1]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 13))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C1
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,2]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 17 7 false (-1))),
.leaf (.basic (.side 14 3 false (0))),
.leaf (.basic (.side 18 7 false (-1))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 29 7 false (0))),
.leaf (.basic (.side 14 4 true (-2))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 17 7 false (0))),
.leaf (.basic (.side 24 7 false (0))),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.basic (.side 22 7 false (0))),
.leaf (.basic (.side 14 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.last (4,true) 38),
.leaf (.basic (.side 9 15 false (3))),
.leaf (.basic (.side 20 7 false (0))),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 17 7 false (0))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 13 4 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C2
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,8]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 19)),
.leaf (.basic (.side 14 10 false (2))),
.leaf (.basic (.side 17 3 false (1))),
.leaf (.basic (.side 14 8 false (2))),
.leaf (.last (4,true) 21),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,2,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 17 4 true (-1))),
.leaf (.basic (.side 17 6 false (1))),
.leaf (.basic (.side 14 7 false (2))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 17 7 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 17 5 false (1))),
.leaf (.basic (.side 17 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[32,32,32,4,32,32,64],[16,32,2,34,64,32,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,8,64],[16,46,2,46,64,46,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,34,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 18 2 false (0))),
.leaf (.last (4,true) 20),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 16 4 true (-1))),
.leaf (.basic (.side 19 1 false (-1))),
.leaf (.basic (.side 13 7 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C2
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C3
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,14]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 16)),
.leaf (.basic (.side 20 5 false (-1))),
.leaf (.basic (.side 14 3 false (0))),
.leaf (.basic (.side 17 5 false (-1))),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 32),
.leaf (.basic (.side 14 4 true (-2))),
.leaf (.basic (.side 14 6 false (0))),
.leaf (.basic (.side 17 5 false (0))),
.leaf (.last (4,true) 34),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.last (4,true) 32),
.leaf (.basic (.side 14 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.last (4,true) 30),
.leaf (.last (4,true) 34),
.leaf (.last (4,true) 30),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 15 2 false (-1))),
.leaf (.last (4,true) 17),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 17 5 false (0))),
.leaf (.basic (.side 16 1 false (-2))),
.leaf (.basic (.side 13 4 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C3
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C4
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,20]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (4,true) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 15)),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 23),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 14 2 true (1))),
.leaf (.basic (.side 18 13 true (0))),
.leaf (.last (5,false) 19),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 10 6 true (1))),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 31),
.leaf (.last (5,false) 22),
.leaf (.last (5,false) 27),
.leaf (.last (5,false) 24),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.basic (.side 9 13 true (0))),
.leaf (.basic (.side 9 11 true (1))),
.leaf (.last (5,false) 18),
.leaf (.last (5,false) 20),
.leaf (.last (5,false) 18),
.leaf (.basic (.side 17 5 true (3))),
.leaf (.basic (.side 10 8 true (0))),
.leaf (.basic (.side 0 23 true (0))),
.leaf (.last (5,false) 19),
.leaf (.basic (.side 0 23 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C4
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C5
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,3]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 16 11 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C6
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,9]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 18 11 false (0))),
.leaf (.basic (.side 22 3 false (2))),
.leaf (.basic (.side 18 9 false (0))),
.leaf (.last (4,true) 19),
.leaf (.basic (.side 20 15 true (0))),
.leaf (.basic (.side 14 4 true (1))),
.leaf (.basic (.side 18 6 false (1))),
.leaf (.basic (.side 10 8 true (1))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 25 7 false (2))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 23 5 false (2))),
.leaf (.basic (.side 18 11 false (1))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.basic (.side 9 15 true (0))),
.leaf (.basic (.side 9 13 true (1))),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 18),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 24 1 false (0))),
.leaf (.basic (.side 0 25 true (0))),
.leaf (.basic (.side 22 1 false (0))),
.leaf (.basic (.side 0 25 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C6
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C7
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,15]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 17)),
.leaf (.basic (.side 14 13 false (1))),
.leaf (.basic (.side 15 3 false (1))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.last (4,true) 19),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,2,64],[16,34,2,34,64,2,64],64⟩),
.leaf (.basic (.side 14 4 true (-1))),
.leaf (.basic (.side 14 6 false (1))),
.leaf (.basic (.side 14 10 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,2,64],64⟩),
.leaf (.basic (.side 14 7 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,2,64],64⟩),
.leaf (.basic (.side 14 5 false (1))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,34,64],[16,34,2,34,64,2,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,8,64],[16,46,2,46,64,2,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,34,64],[16,34,2,34,64,2,64],64⟩),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 16 2 false (0))),
.leaf (.last (4,true) 18),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 14 7 false (1))),
.leaf (.basic (.side 17 1 false (-1))),
.leaf (.basic (.side 13 5 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C8
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,21]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 10 4 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C8
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C9
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,4]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.basic (.side 9 27 false (3))),
.leaf (.basic (.side 18 3 false (0))),
.leaf (.basic (.side 9 25 false (3))),
.leaf (.last (4,true) 22),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,2,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 17 4 true (-2))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 16 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 9 19 false (3))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 13 8 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C10
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,10]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 27)),
.leaf (.basic (.side 15 14 false (2))),
.leaf (.basic (.side 25 3 false (1))),
.leaf (.basic (.side 17 12 false (2))),
.leaf (.last (4,true) 29),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,2,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 24 4 true (-1))),
.leaf (.basic (.side 22 6 false (1))),
.leaf (.basic (.side 17 11 false (2))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 21 7 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 23 5 false (1))),
.leaf (.basic (.side 21 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[32,32,32,4,32,32,64],[16,32,2,34,64,32,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,8,64],[16,46,2,46,64,46,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,34,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 26 2 false (0))),
.leaf (.last (4,true) 28),
.leaf (.basic (.side 26 2 false (0))),
.leaf (.last (4,true) 28),
.leaf (.basic (.side 27 1 false (-1))),
.leaf (.basic (.side 20 8 true (-1))),
.leaf (.basic (.side 27 1 false (-1))),
.leaf (.basic (.side 13 15 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C11
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,16]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 20)),
.leaf (.far 5 false ⟨0,[0,1,2,1,3,4,3,3,3,3],[128,256,8,512,512,256,128,256,32768,512,512,1073742336,33554432,67108864,2097152,134217728,1073742336,256,524288,1048576,2097152,1075839488,1075839488,1076888064,524288,1048576,2097152,512,2097152,512,1073741824],[512,1,512,512,1073741824,512,1073741824,4096,512,512,1073741824,512,512,262144,512,134217728,1073741824,134217728,1075839488,262144,1075839488,2097152,1073741824,1075839488,1073741824,262144,1075839488,2097152,1073741824,512,1073741824],1476229120⟩),
.leaf (.basic (.side 18 3 false (0))),
.leaf (.far 4 true ⟨0,[0,1,2,3,2,1,2,3],[524288,1048576,8388608,256,2048,64,22020096,8388608,8388608,1048576,8388608,262144,18350080,5242880,8650752,256,2048,64,1048576,8388608,8650752,1048576,8388608,262144,16777216],[1024,8388608,128,524288,16777216,256,4194304,8388608,524288,8388608,16777216,1048576,1024,25427968,128,524288,16777216,256,4194304,8388608,524288,9961472,16777216,1048576,16777216],16912480⟩),
.leaf (.last (4,true) 22),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,2,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 17 4 true (-2))),
.leaf (.basic (.side 15 6 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 14 7 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 16 5 false (0))),
.leaf (.basic (.side 14 11 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,8,64],[16,46,2,46,64,4,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 19 2 false (-1))),
.leaf (.last (4,true) 21),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,38,64],[16,38,2,38,64,4,64],64⟩),
.leaf (.basic (.side 20 1 false (-2))),
.leaf (.basic (.side 13 8 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C12
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,22]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 23)),
.leaf (.basic (.side 14 12 false (2))),
.leaf (.basic (.side 21 3 false (1))),
.leaf (.basic (.side 15 10 false (2))),
.leaf (.last (4,true) 25),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,2,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 20 4 true (-1))),
.leaf (.basic (.side 19 6 false (1))),
.leaf (.basic (.side 15 9 false (2))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 19 7 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[38,38,38,4,32,4,64],[16,38,2,38,64,38,64],64⟩),
.leaf (.basic (.side 19 5 false (1))),
.leaf (.basic (.side 19 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[32,32,32,4,32,32,64],[16,32,2,34,64,32,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,8,64],[16,46,2,46,64,46,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[34,34,34,4,32,34,64],[16,34,2,34,64,34,64],64⟩),
.leaf (.basic (.side 22 2 false (0))),
.leaf (.last (4,true) 24),
.leaf (.basic (.side 22 2 false (0))),
.leaf (.last (4,true) 24),
.leaf (.basic (.side 23 1 false (-1))),
.leaf (.basic (.side 18 6 true (-1))),
.leaf (.basic (.side 23 1 false (-1))),
.leaf (.basic (.side 13 11 false (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C13
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,5]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.split (5,false) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],
.leaf (.basic (.halt 22)),
.leaf (.basic (.side 14 18 false (1))),
.leaf (.basic (.side 20 3 false (0))),
.leaf (.basic (.side 14 16 false (1))),
.leaf (.last (4,true) 24),
.leaf (.basic (.side 37 19 false (2))),
.leaf (.basic (.side 19 4 true (-2))),
.leaf (.basic (.side 17 6 false (0))),
.leaf (.basic (.side 14 15 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,4,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.basic (.side 16 7 false (0))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,4,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.basic (.side 18 5 false (0))),
.leaf (.basic (.side 14 11 false (1))),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,46,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,8,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.far 1 true ⟨0,[0,0],[46,46,46,4,32,46,64],[16,46,2,46,64,8,64],64⟩),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.last (4,true) 23),
.leaf (.basic (.side 21 2 false (-1))),
.leaf (.last (4,true) 23),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 14 12 false (1))),
.leaf (.basic (.side 22 1 false (-2))),
.leaf (.basic (.side 13 10 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C14
def codes : List Nat := [21,18,22,8,11,15,16,23,19,0,0,11]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 3 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 3 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code8.C19.C23.C14
