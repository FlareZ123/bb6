import XorRaw13308A
import XorRaw13308B
import XorRaw13310

namespace BB6.Agent10Raw133XorBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot

theorem all_cover (B : Nat) :
    Cover (WeightedBound B) BB6.Agent10XorRaw13308A.table ∧
    Cover (WeightedBound B) BB6.Agent10XorRaw13308B.table ∧
    Cover (WeightedBound B) BB6.Agent10XorRaw13310.table :=
  ⟨BB6.Agent10XorRaw13308A.cover B, BB6.Agent10XorRaw13308B.cover B, BB6.Agent10XorRaw13310.cover B⟩

#print axioms all_cover
end BB6.Agent10Raw133XorBank
