import D1SecondLevel83Factored
import ZeroRCParent

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace BB6.Agent14F0ZeroRCCrosswalk

open BB6Coverage BB6.Agent31ThreeHole BB6.Agent6D1SecondLevel83Factored

def rowRCParent : PartialMachine :=
  BB6.Agent6F0.parent ⟨false,true,2⟩

theorem rowRCParent_frontier_count :
    (frontier.filter (fun p => tableOK p rowRCParent)).length = 1 := by
  decide +kernel

def frontier82 : List PartialMachine :=
  frontier.filter (fun p => !(tableOK p rowRCParent))

theorem frontier82_length : frontier82.length = 82 := by
  decide +kernel

theorem cover_of_frontier82 (B : Nat)
    (hB : 1191389403583 ≤ B)
    (h8 : Cover (WeightedBound 3000) BB6.Agent6D1EightReduce.p)
    (h9 : Cover (WeightedBound 3000) BB6.Agent6D1NineReduce.p)
    (h60 : Cover (WeightedBound 3000) (c 0))
    (h64 : Cover (WeightedBound 3000) (c 4))
    (h66 : Cover (WeightedBound 3000) (c 6))
    (h69 : Cover (WeightedBound 3000) (c 9))
    (h616 : Cover (WeightedBound 3000) (c 16))
    (h82 : ∀ p ∈ frontier82, Cover (WeightedBound B) p) :
    Cover (WeightedBound B) BB6.Agent6D1ZeroRD.p := by
  apply cover_of_frontier B (by omega) h8 h9 h60 h64 h66 h69 h616
  intro p hp
  by_cases hm : tableOK p rowRCParent = true
  · have heq : p = rowRCParent := tableOK_sound p rowRCParent hm
    subst p
    exact BB6.Agent14F0ZeroRCParent.parent_cover B hB
  · exact h82 p (List.mem_filter.mpr ⟨hp, by
      change !(tableOK p rowRCParent) = true
      cases hval : tableOK p rowRCParent with
      | false => rfl
      | true => exact False.elim (hm hval)
    ⟩)

#print axioms rowRCParent_frontier_count
#print axioms frontier82_length
#print axioms cover_of_frontier82

end BB6.Agent14F0ZeroRCCrosswalk
