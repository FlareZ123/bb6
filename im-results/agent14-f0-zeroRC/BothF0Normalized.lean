import ZeroRCParent
import OneREParent
import Raw139NormalizedCertified20Finite

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent14F0BothNormalized
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedCertified20Finite

theorem leafRC_eq :
    sameTable (leaf rowRC) BB6.Agent14F0ZeroRCRecursive.ctr = true := by decide
theorem leafRE_eq :
    sameTable (leaf rowRE) BB6.Agent14F0OneRE.ctr = true := by decide
theorem rowRC_parent_eq :
    sameTable (child rowRC.1 rowRC.2)
      (BB6.Agent6F0.parent ⟨false,true,2⟩) = true := by decide
theorem rowRE_parent_eq :
    sameTable (child rowRE.1 rowRE.2)
      (BB6.Agent6F0.parent ⟨true,true,4⟩) = true := by decide

def afterBoth : List PartialMachine :=
  normalizedAfterSourceAcceptedTwenty.filter
    (fun p => !(sameTable p (leaf rowRC) || sameTable p (leaf rowRE)))

theorem afterBoth_count : afterBoth.length = 45 := by decide

-- Exact crosswalk probes for independently source-accepted Raw139 parents.
def agent3D0LF1Table : PartialMachine :=
  FAR.fromCodes [7,24,11,24,14,24,22,16,24,13,24,24]

theorem agent3D0LF1_afterBoth_count :
    (afterBoth.filter (fun p => sameTable p agent3D0LF1Table)).length = 1 := by
  decide

def agent14D0OneLFTable : PartialMachine :=
  FAR.fromCodes [7,24,11,24,14,24,22,16,12,11,24,24]

theorem agent14D0OneLF_afterBoth_count :
    (afterBoth.filter (fun p => sameTable p agent14D0OneLFTable)).length = 1 := by
  decide


theorem remaining_from_45 (B : Nat) (hB : 1191389403583 ≤ B)
    (h20 : ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound B) q)
    (h45 : ∀ p ∈ afterBoth, Cover (WeightedBound B) p) :
    ∀ p ∈ remainingTables, Cover (WeightedBound B) p := by
  apply remainingTables_cover_from_47_certified B h20
  intro p hp
  by_cases hrc : sameTable p (leaf rowRC) = true
  · rw [sameTable_sound hrc, sameTable_sound leafRC_eq]
    exact BB6.Agent14F0ZeroRCParent.leaf_cover B hB
  by_cases hre : sameTable p (leaf rowRE) = true
  · rw [sameTable_sound hre, sameTable_sound leafRE_eq]
    exact BB6.Agent14F0OneRE.cover B
  apply h45
  exact List.mem_filter.mpr ⟨hp, by simp [hrc,hre]⟩

theorem raw139_from_45 (B : Nat) (hB : 1191389403583 ≤ B)
    (h20 : ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound B) q)
    (h45 : ∀ p ∈ afterBoth, Cover (WeightedBound B) p)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound B) (child r.1 r.2))
    (hf : Cover (WeightedBound B) p7) :
    Cover (WeightedBound B) p0 := by
  apply raw139_cover B (by omega) ha (remaining_from_45 B hB h20 h45) _ _ hf
  · intro _
    rw [sameTable_sound rowRC_parent_eq]
    exact BB6.Agent14F0ZeroRCParent.parent_cover B hB
  · intro _
    rw [sameTable_sound rowRE_parent_eq]
    exact BB6.Agent14F0OneREParent.parent_cover B (by omega)

#print axioms afterBoth_count
#print axioms remaining_from_45
#print axioms raw139_from_45
end BB6.Agent14F0BothNormalized
