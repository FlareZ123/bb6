import Agent30Raw133Join6Closed
import Agent10Raw133A19

/-! Consume the accepted A1=0LF and A1=1RB cylinders into the original exact E0=0LA
seven-hole Raw133 child. This is a conditional parent theorem: the 20
remaining ordinary children are still explicit obligations. -/
namespace BB6.Agent10Raw133Join7V2
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def parent : PartialMachine := BB6.Agent1Raw133.child ⟨false,false,0⟩
def child (mv : Move) : PartialMachine := refine parent (0,true) (some mv)

theorem a05_identity : child ⟨false,false,5⟩ = Agent10Raw133Join6V11.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem a19_identity : child ⟨true,true,1⟩ = Agent10Raw133A19.parent :=
  tableOK_sound _ _ (by decide +kernel)

def cut : Cut := .split 5 (0,true) (byCutMove [
.closed (.cycle 3 7 false (3)),
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.bounded Agent10Raw133Join6V11.parent (2^280) (fun m hm => Agent30Raw133Join6Closed.six_hole_cover.sound m hm),
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.bounded Agent10Raw133A19.parent 1000000 (fun m hm => Agent10Raw133A19.cover.sound m hm),
.unresolved,
.unresolved,
.closed (.cycle 4 2 false (2)),
.unresolved])

def frontier := residuals parent 5 cut
def remaining : List PartialMachine := frontier.map Prod.snd

theorem checked : check (2^280) parent 5 cut = true := by decide +kernel
theorem frontier_count : remaining.length = 20 := by decide +kernel
theorem frontier_holes : remaining.all (fun p => Agent10Raw133Join6V12.holeCount p == 6) = true := by decide +kernel
theorem frontier_mass : openMass 7 5 cut = 4882812500 := by decide +kernel

theorem cover_of_remaining
    (hs : ∀ t ∈ remaining, Cover (WeightedBound (2^280)) t) :
    Cover (WeightedBound (2^280)) parent := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals (2^280) (2^280) parent 5 cut (by omega) (by omega)
  · exact BB6.Agent1Raw133.child_support ⟨false,false,0⟩
  · exact BB6.Agent1Raw133.child_root ⟨false,false,0⟩
  · exact BB6.Agent1Raw133.child_nohalt ⟨false,false,0⟩
  · exact checked
  · intro e he m' hm'
    exact (hs e.2 (List.mem_map.mpr ⟨e,he,rfl⟩)).sound m' hm'
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm

#print axioms a05_identity
#print axioms a19_identity
#print axioms checked
#print axioms frontier_count
#print axioms frontier_holes
#print axioms frontier_mass
#print axioms cover_of_remaining
end BB6.Agent10Raw133Join7V2
