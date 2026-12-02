import ZeroLF

namespace BB6Generated.Raw133E0RE0LFBridge
open BB6Coverage BB6.Agent13BlankDelay

def sourceLB : PartialMachine := BB6.Agent17ZeroLF.p false
def sourceLD : PartialMachine := BB6.Agent17ZeroLF.p true

theorem safeLB (m : Machine) (hm : compatible sourceLB m) : WeightedBound 120000 m :=
  weighted_never 120000 m (BB6.Agent17ZeroLF.never false m hm)
theorem safeLD (m : Machine) (hm : compatible sourceLD m) : WeightedBound 120000 m :=
  weighted_never 120000 m (BB6.Agent17ZeroLF.never true m hm)

#print axioms safeLB
#print axioms safeLD
end BB6Generated.Raw133E0RE0LFBridge
