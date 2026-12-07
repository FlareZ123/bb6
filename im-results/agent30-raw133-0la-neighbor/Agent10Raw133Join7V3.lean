import Agent10Raw133Join7V2
import Agent10Raw133A06
import Agent10Raw133A07
import Agent10Raw133A08
import Agent10Raw133A20

/-! Consume four independently accepted six-hole Covers at the original E0=0LA seven-hole receiver. Six bounded ordinary children and two cycle children leave 16 exact residuals. -/
namespace BB6.Agent10Raw133Join7V3
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024

def parent : PartialMachine := Agent10Raw133Join7V2.parent
def child (mv : Move) : PartialMachine := refine parent (0,true) (some mv)

theorem a05_identity : child ⟨false,false,5⟩ = Agent10Raw133Join6V11.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem a19_identity : child ⟨true,true,1⟩ = Agent10Raw133A19.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem a06_identity : child ⟨false,true,0⟩ = Agent10Raw133A06.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem a07_identity : child ⟨false,true,1⟩ = Agent10Raw133A07.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem a08_identity : child ⟨false,true,2⟩ = Agent10Raw133A08.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem a20_identity : child ⟨true,true,2⟩ = Agent10Raw133A20.parent :=
  tableOK_sound _ _ (by decide +kernel)

def cut : Cut := .split 5 (0,true) (byCutMove [
.closed (.cycle 3 7 false (3)),
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.bounded Agent10Raw133Join6V11.parent (2^280) (fun m hm => Agent30Raw133Join6Closed.six_hole_cover.sound m hm),
.bounded Agent10Raw133A06.parent 1000000 (fun m hm => Agent10Raw133A06.cover.sound m hm),
.bounded Agent10Raw133A07.parent 1000000 (fun m hm => Agent10Raw133A07.cover.sound m hm),
.bounded Agent10Raw133A08.parent 1000000 (fun m hm => Agent10Raw133A08.cover.sound m hm),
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
.bounded Agent10Raw133A20.parent 1000000 (fun m hm => Agent10Raw133A20.cover.sound m hm),
.unresolved,
.closed (.cycle 4 2 false (2)),
.unresolved])

def frontier := residuals parent 5 cut
def remaining : List PartialMachine := frontier.map Prod.snd

theorem checked : check (2^280) parent 5 cut = true := by decide +kernel
theorem frontier_count : remaining.length = 16 := by decide +kernel
theorem frontier_holes : remaining.all (fun p => Agent10Raw133Join6V12.holeCount p == 6) = true := by decide +kernel
theorem frontier_mass : openMass 7 5 cut = 3906250000 := by decide +kernel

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
#print axioms a06_identity
#print axioms a07_identity
#print axioms a08_identity
#print axioms a20_identity
#print axioms checked
#print axioms frontier_count
#print axioms frontier_holes
#print axioms frontier_mass
#print axioms cover_of_remaining
end BB6.Agent10Raw133Join7V3
