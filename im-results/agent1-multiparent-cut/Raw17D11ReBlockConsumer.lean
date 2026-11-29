import BlockFARBridge2
import Raw17D11ReBlockProof
import WeightedTNF

namespace BB6Generated.Raw17D11ReBlock
open BB6Coverage BB6.Agent13BlankDelay

def sourceTable : PartialMachine :=
  BB6BlockFAR2.partialTable BB6BlockFAR2.Raw17D11ReBlock.machine

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  weighted_never 1000 m (BB6BlockFAR2.transfer_never _ m hm BB6BlockFAR2.Raw17D11ReBlock.never)

#print axioms safe
end BB6Generated.Raw17D11ReBlock
