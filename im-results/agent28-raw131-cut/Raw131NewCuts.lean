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
import Raw131Closed00678
import Raw131Closed02318
import Raw131Closed02377
import Raw131Closed02379
import Raw131Closed01746
import Raw131Closed00661
import Raw131Closed03500
import Raw131Closed01209
import Raw131Closed01327
import Raw131Closed01202
import Raw131Closed01397
import Raw131Closed02181
import Raw131Closed03621
import Raw131Closed01399
import Raw131Closed00974
import Raw131Closed01396
import Raw131Closed03732
import Raw131Closed00980
import Raw131Closed02014
import Raw131Closed01994
import Raw131Closed01730
import Raw131Closed01290
import Raw131Closed01281
import Raw131Closed02796
import Raw131Closed02806
import Raw131Closed01280
import Raw131Closed02805
import Raw131Closed01278
import Raw131Closed00898
import Raw131Closed02387
import Raw131Closed01287
import Raw131Closed02798
import Raw131Closed01172
import Raw131Closed01275
import Raw131Closed01801
import Raw131Closed01237
import Raw131Closed01802
import Raw131Closed00651
import Raw131Closed03034
import Raw131Closed01729
import Raw131Closed01743
import Raw131Closed03081
import Raw131Closed00725
import Raw131Closed03083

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
  ⟨R00678.p, R00678.bound⟩,
  ⟨R02318.p, R02318.bound⟩,
  ⟨R02377.p, R02377.bound⟩,
  ⟨R02379.p, R02379.bound⟩,
  ⟨R01746.p, R01746.bound⟩,
  ⟨R00661.p, R00661.bound⟩,
  ⟨R03500.p, R03500.bound⟩,
  ⟨R01209.p, R01209.bound⟩,
  ⟨R01327.p, R01327.bound⟩,
  ⟨R01202.p, R01202.bound⟩,
  ⟨R01397.p, R01397.bound⟩,
  ⟨R02181.p, R02181.bound⟩,
  ⟨R03621.p, R03621.bound⟩,
  ⟨R01399.p, R01399.bound⟩,
  ⟨R00974.p, R00974.bound⟩,
  ⟨R01396.p, R01396.bound⟩,
  ⟨R03732.p, R03732.bound⟩,
  ⟨R00980.p, R00980.bound⟩,
  ⟨R02014.p, R02014.bound⟩,
  ⟨R01994.p, R01994.bound⟩,
  ⟨R01730.p, R01730.bound⟩,
  ⟨R01290.p, R01290.bound⟩,
  ⟨R01281.p, R01281.bound⟩,
  ⟨R02796.p, R02796.bound⟩,
  ⟨R02806.p, R02806.bound⟩,
  ⟨R01280.p, R01280.bound⟩,
  ⟨R02805.p, R02805.bound⟩,
  ⟨R01278.p, R01278.bound⟩,
  ⟨R00898.p, R00898.bound⟩,
  ⟨R02387.p, R02387.bound⟩,
  ⟨R01287.p, R01287.bound⟩,
  ⟨R02798.p, R02798.bound⟩,
  ⟨R01172.p, R01172.bound⟩,
  ⟨R01275.p, R01275.bound⟩,
  ⟨R01801.p, R01801.bound⟩,
  ⟨R01237.p, R01237.bound⟩,
  ⟨R01802.p, R01802.bound⟩,
  ⟨R00651.p, R00651.bound⟩,
  ⟨R03034.p, R03034.bound⟩,
  ⟨R01729.p, R01729.bound⟩,
  ⟨R01743.p, R01743.bound⟩,
  ⟨R03081.p, R03081.bound⟩,
  ⟨R00725.p, R00725.bound⟩,
  ⟨R03083.p, R03083.bound⟩]

theorem newCuts_frontier {α : Type} {T : Nat} (hT : 1000 ≤ T)
    (frontier : List (α × PartialMachine))
    (hrest : ∀ e ∈ remaining newCuts frontier, ∀ m, compatible e.2 m → WeightedBound T m) :
    ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m :=
  frontier_bound hT newCuts frontier hrest

#print axioms newCuts_frontier
end BB6.Agent28Raw131
