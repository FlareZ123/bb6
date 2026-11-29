import Raw34D1RDC1LBB1Code12Core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan

namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C0
def codes : List Nat := [21,0,22,12,11,15,16,23,0,1,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.halt 11))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C0
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C1
def codes : List Nat := [21,0,22,12,11,15,16,23,0,2,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 0 17 true (0)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C1
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C5
def codes : List Nat := [21,0,22,12,11,15,16,23,0,3,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 4 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C5
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C7
def codes : List Nat := [21,0,22,12,11,15,16,23,0,15,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 8 4 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C7
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C9
def codes : List Nat := [21,0,22,12,11,15,16,23,0,4,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 9 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C9
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C10
def codes : List Nat := [21,0,22,12,11,15,16,23,0,10,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 15 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C10
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C11
def codes : List Nat := [21,0,22,12,11,15,16,23,0,16,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C11
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C12
def codes : List Nat := [21,0,22,12,11,15,16,23,0,22,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 2 13 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C12
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C13
def codes : List Nat := [21,0,22,12,11,15,16,23,0,5,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 13 9 false (1)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C13
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C14
def codes : List Nat := [21,0,22,12,11,15,16,23,0,11,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 5 7 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C14
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C15
def codes : List Nat := [21,0,22,12,11,15,16,23,0,17,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.far 1 false ⟨0,[0,0],[2,4,8,8,64,64,64],[64,16,8,8,8,64,64],112⟩)]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C15
namespace BB6.Agent23Raw34D1RDC1LBB1Code12.C16
def codes : List Nat := [21,0,22,12,11,15,16,23,0,23,0,0]
def parent : PartialMachine := table codes
def nodes : Array (PlanNode CompactCert) := #[
.leaf (.basic (.side 9 5 true (2)))]
theorem checked : checkWith nodes [] (compactCheck 431) 5 0 parent = true := by decide +kernel
theorem cover : Cover (WeightedBound 431) parent :=
  checkWith_sound nodes [] (compactCheck 431) (compactCheck_sound 431)
    (by intro j row hj; simp at hj) 5 0 parent checked
#print axioms cover
end BB6.Agent23Raw34D1RDC1LBB1Code12.C16
