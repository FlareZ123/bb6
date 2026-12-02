import HardRootChecks
import Raw133Base
import Raw131Adapter
import H272Raw133Adapter

namespace BB6.Agent30Raw133Neighbor
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def parent : PartialMachine := forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩, some ⟨true,true,2⟩, some ⟨true,true,0⟩, some ⟨false,true,3⟩, some ⟨false,true,1⟩, some ⟨true,false,4⟩, none, some ⟨false,false,0⟩, none, none, some ⟨true,false,0⟩])
def child (mv : Move) : PartialMachine := refine parent (5,false) (some mv)
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide +kernel
theorem parent_nohalt : weightedTNFNoAssignedHalt parent := ordinaryParentCheck_sound _ (by decide +kernel)
theorem parent_support : TNFSupport parent 6 := support6 parent
theorem parent_query : BB6.Agent10ZipAudit.zipQueryOK 1000 parent 17 (5,false) = true := by decide +kernel

end BB6.Agent30Raw133Neighbor
