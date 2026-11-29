import Raw133C1Gap

namespace BB6Generated.Raw133C1GapBridge
open BB6Coverage BB6.Agent13BlankDelay

def sourceTable : PartialMachine := BB6.Agent17C1Gap.p

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 1000 m :=
  BB6.Agent17C1Gap.safe m hm

#print axioms safe
end BB6Generated.Raw133C1GapBridge
