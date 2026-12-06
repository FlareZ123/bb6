import Agent10Raw133Join5
import Agent10Raw133F06
import Agent10Raw133F1RA
import Agent10Raw133F07
import Agent10Raw133F02
import Agent10Raw133F05Closed
import Agent10Raw133F13
import Agent10Raw133F11
import Agent30Raw133F01Closed
import Agent10Raw133F21Closed
import Agent10Raw133F23
import Agent10Raw133F08
import Agent10Raw133F10
import Agent10Raw133F19

namespace BB6.Agent10Raw133Join6V11
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def parent : PartialMachine := forgetHaltRows (literal [
  some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none,
  some ⟨false,true,3⟩, none, some ⟨true,false,4⟩, none,
  some ⟨false,false,0⟩, none, none, none])
def child (mv : Move) : PartialMachine := refine parent (5,true) (some mv)

def cut : Cut := .split 6 (5,true) (byCutMove [
.closed (.cycle 3 7 false (3)),
.bounded BB6.Agent30Raw133F01.parent 1000000 (fun m hm => BB6.Agent30Raw133F01.cover.sound m hm),
.bounded BB6.Agent10Raw133F02.parent 1000000 (fun m hm => BB6.Agent10Raw133F02.cover.sound m hm),
.unresolved,
.closed (.cycle 3 8 false (3)),
.bounded BB6.Agent10Raw133F05.parent 1000000 (fun m hm => BB6.Agent10Raw133F05.cover.sound m hm),
.bounded BB6.Agent10Raw133F06.parent 1000000 (fun m hm => BB6.Agent10Raw133F06.cover.sound m hm),
.bounded BB6.Agent10Raw133F07.parent 1000000 (fun m hm => BB6.Agent10Raw133F07.cover.sound m hm),
.bounded BB6.Agent10Raw133F08.parent 1000000 (fun m hm => BB6.Agent10Raw133F08.cover.sound m hm),
.unresolved,
.bounded BB6.Agent10Raw133F10.parent 1000000 (fun m hm => BB6.Agent10Raw133F10.cover.sound m hm),
.bounded BB6.Agent10Raw133F11.parent 1000000 (fun m hm => BB6.Agent10Raw133F11.cover.sound m hm),
.bounded BB6.Agent10Raw133Join5.parent (2^280) (fun m hm => BB6.Agent10Raw133Join5.five_hole_cover.sound m hm),
.bounded BB6.Agent10Raw133F13.parent 1000000 (fun m hm => BB6.Agent10Raw133F13.cover.sound m hm),
.unresolved,
.unresolved,
.unresolved,
.unresolved,
.bounded BB6.Agent10Raw133F1RA.parent 1000000 (fun m hm => BB6.Agent10Raw133F1RA.cover.sound m hm),
.bounded BB6.Agent10Raw133F19.parent 1000000 (fun m hm => BB6.Agent10Raw133F19.cover.sound m hm),
.unresolved,
.bounded BB6.Agent10Raw133F21.parent 1000000 (fun m hm => BB6.Agent10Raw133F21.cover.sound m hm),
.unresolved,
.bounded BB6.Agent10Raw133F23.parent 60000000 (fun m hm => BB6.Agent10Raw133F23.cover.sound m hm)])

def targetTables : List PartialMachine := [
child ⟨false,false,3⟩,
child ⟨false,true,3⟩,
child ⟨true,false,2⟩,
child ⟨true,false,3⟩,
child ⟨true,false,4⟩,
child ⟨true,false,5⟩,
child ⟨true,true,2⟩,
child ⟨true,true,4⟩]
def frontier := residuals parent 6 cut

theorem f11_identity : child ⟨false,true,5⟩ = BB6.Agent10Raw133F11.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem f01_identity : child ⟨false,false,1⟩ = BB6.Agent30Raw133F01.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem f21_identity : child ⟨true,true,3⟩ = BB6.Agent10Raw133F21.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem f23_identity : child ⟨true,true,5⟩ = BB6.Agent10Raw133F23.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem f08_identity : child ⟨false,true,2⟩ = BB6.Agent10Raw133F08.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem f10_identity : child ⟨false,true,4⟩ = BB6.Agent10Raw133F10.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem f19_identity : child ⟨true,true,1⟩ = BB6.Agent10Raw133F19.parent :=
  tableOK_sound _ _ (by decide +kernel)

theorem checked : check (2^280) parent 6 cut = true := by decide +kernel
theorem frontier_count : frontier.length = 8 := by decide +kernel
theorem frontier_mass : openMass 6 6 cut = 78125000 := by decide +kernel
theorem frontier_exact : frontier.all (fun e => targetTables.any (fun t => tableOK e.2 t)) = true := by decide +kernel

theorem six_hole_cover_of_remaining
    (hs : ∀ t ∈ targetTables, Cover (WeightedBound (2^280)) t) :
    Cover (WeightedBound (2^280)) parent := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals (2^280) (2^280) parent 6 cut (by omega) (by omega)
    (support6 parent) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked
  · intro e he m' hm'
    change e ∈ frontier at he
    obtain ⟨t,ht,heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp frontier_exact e he)
    have htab := tableOK_sound _ _ heq
    exact (hs t ht).sound m' (htab ▸ hm')
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm

#print axioms f11_identity
#print axioms f01_identity
#print axioms f21_identity
#print axioms f23_identity
#print axioms f08_identity
#print axioms f10_identity
#print axioms f19_identity
#print axioms checked
#print axioms frontier_count
#print axioms frontier_mass
#print axioms frontier_exact
#print axioms six_hole_cover_of_remaining
end BB6.Agent10Raw133Join6V11
