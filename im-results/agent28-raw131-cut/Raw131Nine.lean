import Raw131KnownFilter
import Raw131Closed00679
import Raw131Closed01173
import Raw131Closed01194
import Raw131Closed01195
import Raw131Closed01257
import Raw131Closed01706
import Raw131Closed02365
import Raw131Closed02763
import Raw131Closed02764

namespace BB6.Agent28Raw131
open BB6Coverage BB6.Agent13BlankDelay

def nine : List (BoundEntry 1000) := [
  ⟨R00679.p, R00679.bound⟩,
  ⟨R01173.p, R01173.bound⟩,
  ⟨R01194.p, R01194.bound⟩,
  ⟨R01195.p, R01195.bound⟩,
  ⟨R01257.p, R01257.bound⟩,
  ⟨R01706.p, R01706.bound⟩,
  ⟨R02365.p, R02365.bound⟩,
  ⟨R02763.p, R02763.bound⟩,
  ⟨R02764.p, R02764.bound⟩]

theorem nine_frontier {α : Type} {T : Nat} (hT : 1000 ≤ T)
    (frontier : List (α × PartialMachine))
    (hrest : ∀ e ∈ remaining nine frontier, ∀ m, compatible e.2 m → WeightedBound T m) :
    ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m :=
  frontier_bound hT nine frontier hrest

#print axioms nine_frontier
end BB6.Agent28Raw131
