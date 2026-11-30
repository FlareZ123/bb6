import Raw131KnownFilter
import Raw131Closed01765
import Raw131Closed01771
import Raw131Closed01204
import Raw131Closed01736
import Raw131Closed02757
import Raw131Closed01206
import Raw131Closed00665
import Raw131Closed01192
import Raw131Closed00659
import Raw131Closed01268
import Raw131Closed01730
import Raw131Closed01290
import Raw131Closed01281
import Raw131Closed02796

namespace BB6.Agent28Raw131
open BB6Coverage BB6.Agent13BlankDelay

def newCuts : List (BoundEntry 1000) := [
  ⟨R01765.p, R01765.bound⟩,
  ⟨R01771.p, R01771.bound⟩,
  ⟨R01204.p, R01204.bound⟩,
  ⟨R01736.p, R01736.bound⟩,
  ⟨R02757.p, R02757.bound⟩,
  ⟨R01206.p, R01206.bound⟩,
  ⟨R00665.p, R00665.bound⟩,
  ⟨R01192.p, R01192.bound⟩,
  ⟨R00659.p, R00659.bound⟩,
  ⟨R01268.p, R01268.bound⟩,
  ⟨R01730.p, R01730.bound⟩,
  ⟨R01290.p, R01290.bound⟩,
  ⟨R01281.p, R01281.bound⟩,
  ⟨R02796.p, R02796.bound⟩]

theorem newCuts_frontier {α : Type} {T : Nat} (hT : 1000 ≤ T)
    (frontier : List (α × PartialMachine))
    (hrest : ∀ e ∈ remaining newCuts frontier, ∀ m, compatible e.2 m → WeightedBound T m) :
    ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m :=
  frontier_bound hT newCuts frontier hrest

#print axioms newCuts_frontier
end BB6.Agent28Raw131
