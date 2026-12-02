import Raw133E0RE1RFProof

namespace BB6Generated.Raw133E0RE1RFBridge
open BB6Coverage BB6.Agent13BlankDelay

/-- Literal 1RB0LA1RC---0RD1LF1LE0RA0RE1RF1LC0LA, with B1 unassigned. -/
def sourceTable : PartialMachine := BB6.Agent17E0RE1RF.machine

theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 5000 m :=
  BB6.Agent17E0RE1RFProof.safe m hm

#print axioms safe
end BB6Generated.Raw133E0RE1RFBridge
