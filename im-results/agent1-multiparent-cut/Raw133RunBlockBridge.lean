import Raw133RunBlockProof

namespace BB6Generated.Raw133RunBlockBridge
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent17RunBlock BB6.Agent17RunBlockProof

def sourceRC : PartialMachine := table false
def sourceLE : PartialMachine := table true

theorem safeRC (m : Machine) (hm : compatible sourceRC m) : WeightedBound 4000 m :=
  weighted_never 4000 m (BB6.Agent17RunBlockProof.safeRC m hm)
theorem safeLE (m : Machine) (hm : compatible sourceLE m) : WeightedBound 4000 m :=
  weighted_never 4000 m (BB6.Agent17RunBlockProof.safeLE m hm)

#print axioms safeRC
#print axioms safeLE
end BB6Generated.Raw133RunBlockBridge
