import HardRootChecks
import Raw133Base
import Raw131Adapter

namespace BB6.Agent30F03Late
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p0 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,false,1⟩, some ⟨false,true,3⟩, some ⟨false,true,0⟩, some ⟨true,false,4⟩, some ⟨true,false,5⟩, some ⟨false,false,0⟩, none, some ⟨true,true,1⟩, some ⟨false,false,3⟩])
def c0 : Cut := .closed (.last 23700 (4,true))
theorem checked0 : check 1000000 p0 6 c0 = true := by decide +kernel
theorem empty0 : residuals p0 6 c0 = [] := by rfl
theorem p0_cover : Cover (WeightedBound 1000000) p0 := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000000 1000000 p0 6 c0 (by omega) (by omega)
    (support6 p0) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked0
  · intro e he m' hm'
    rw [empty0] at he
    contradiction
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm
#print axioms checked0
#print axioms p0_cover

def p1 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,true,4⟩, some ⟨false,false,0⟩, some ⟨false,true,0⟩, some ⟨true,false,2⟩, some ⟨false,false,3⟩])
def c1 : Cut := .closed (.last 45803 (1,true))
theorem checked1 : check 1000000 p1 6 c1 = true := by decide +kernel
theorem empty1 : residuals p1 6 c1 = [] := by rfl
theorem p1_cover : Cover (WeightedBound 1000000) p1 := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000000 1000000 p1 6 c1 (by omega) (by omega)
    (support6 p1) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked1
  · intro e he m' hm'
    rw [empty1] at he
    contradiction
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm
#print axioms checked1
#print axioms p1_cover

def p2 : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,0⟩, some ⟨true,false,4⟩, some ⟨false,true,5⟩, some ⟨false,false,0⟩, some ⟨false,true,4⟩, some ⟨false,true,4⟩, some ⟨false,false,3⟩])
def c2 : Cut := .closed (.last 29600 (1,true))
theorem checked2 : check 1000000 p2 6 c2 = true := by decide +kernel
theorem empty2 : residuals p2 6 c2 = [] := by rfl
theorem p2_cover : Cover (WeightedBound 1000000) p2 := by
  apply Cover.leaf
  intro m hm
  apply bound_of_residuals 1000000 1000000 p2 6 c2 (by omega) (by omega)
    (support6 p2) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked2
  · intro e he m' hm'
    rw [empty2] at he
    contradiction
  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm
#print axioms checked2
#print axioms p2_cover

end BB6.Agent30F03Late
