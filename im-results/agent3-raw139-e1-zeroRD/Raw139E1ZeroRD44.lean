import BothF0Normalized
import FARCheck

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent3Raw139E1ZeroRD44
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedCertified20Finite
open BB6.Agent14F0BothNormalized

/-- Exact literal from the receiving normalized Raw139 roster, not a child
    of either F0 continuation. -/
def target : PartialMachine :=
  fromCodes [7,24,11,24,14,24,24,16,24,13,24,24]

theorem target_is_row :
    sameTable (leaf (1, ⟨false,true,3⟩)) target = true := by
  decide +kernel

theorem target_occurs_once :
    (afterBoth.filter (fun p => sameTable p target)).length = 1 := by
  decide +kernel

def afterE1 : List PartialMachine :=
  afterBoth.filter (fun p => !(sameTable p target))

theorem afterE1_count : afterE1.length = 44 := by
  decide +kernel

/-- This is a local Raw139 refinement, not a global roster decrement. The
    exact parent, twenty earlier parents, sibling rows and p7 are retained
    explicitly until a source consumer supplies their respective Covers. -/
theorem raw139_from_44 (B : Nat) (hB : 1191389403583 ≤ B)
    (h20 : ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound B) q)
    (hTarget : Cover (WeightedBound B) target)
    (h44 : ∀ p ∈ afterE1, Cover (WeightedBound B) p)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound B) (child r.1 r.2))
    (hf : Cover (WeightedBound B) p7) :
    Cover (WeightedBound B) p0 := by
  apply raw139_from_45 B hB h20 _ ha hf
  intro p hp
  by_cases he : sameTable p target = true
  · rw [sameTable_sound he]
    exact hTarget
  · exact h44 p (List.mem_filter.mpr ⟨hp, by simp [he]⟩)

#print axioms target_is_row
#print axioms target_occurs_once
#print axioms afterE1_count
#print axioms raw139_from_44
end BB6.Agent3Raw139E1ZeroRD44
