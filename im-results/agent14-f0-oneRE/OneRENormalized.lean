import OneREParent
import Raw139NormalizedCertified19Finite

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace BB6.Agent14F0OneRENormalized
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedCertified19Finite

theorem leaf_eq :
    sameTable (leaf rowRE) BB6.Agent14F0OneRE.ctr = true := by decide

theorem leaf_cover (B : Nat) : Cover (WeightedBound B) (leaf rowRE) := by
  rw [sameTable_sound leaf_eq]
  exact BB6.Agent14F0OneRE.cover B

theorem rowRE_parent_eq :
    sameTable (child rowRE.1 rowRE.2)
      (BB6.Agent6F0.parent ⟨true,true,4⟩) = true := by decide

theorem rowRE_parent_cover (B : Nat) (hB : 12488 ≤ B) :
    Cover (WeightedBound B) (child rowRE.1 rowRE.2) := by
  rw [sameTable_sound rowRE_parent_eq]
  exact BB6.Agent14F0OneREParent.parent_cover B hB

def afterOneRE : List PartialMachine :=
  normalizedAfterSourceAcceptedNineteen.filter
    (fun p => !(sameTable p (leaf rowRE)))

theorem rowRE_occurs_once :
    (normalizedAfterSourceAcceptedNineteen.filter
      (fun p => sameTable p (leaf rowRE))).length = 1 := by decide

theorem afterOneRE_count : afterOneRE.length = 47 := by decide

theorem remaining_from_47 (B : Nat)
    (h19 : ∀ q ∈ sourceAcceptedNineteen, Cover (WeightedBound B) q)
    (h47 : ∀ p ∈ afterOneRE, Cover (WeightedBound B) p) :
    ∀ p ∈ remainingTables, Cover (WeightedBound B) p := by
  apply remainingTables_cover_from_48_certified B h19
  intro p hp
  by_cases he : sameTable p (leaf rowRE) = true
  · rw [sameTable_sound he]
    exact leaf_cover B
  · apply h47
    apply List.mem_filter.mpr
    exact ⟨hp, by simp [he]⟩

theorem raw139_from_47 (B : Nat) (hB : 12488 ≤ B)
    (h19 : ∀ q ∈ sourceAcceptedNineteen, Cover (WeightedBound B) q)
    (h47 : ∀ p ∈ afterOneRE, Cover (WeightedBound B) p)
    (ha : ∀ r ∈ acceptedRows,
      Cover (WeightedBound B) (child r.1 r.2))
    (hrc : Cover (WeightedBound B) (leaf rowRC) →
      Cover (WeightedBound B) (child rowRC.1 rowRC.2))
    (hf : Cover (WeightedBound B) p7) :
    Cover (WeightedBound B) p0 :=
  raw139_cover B (Nat.le_trans (by decide : 59 ≤ 12488) hB)
    ha (remaining_from_47 B h19 h47) hrc
    (fun _ => rowRE_parent_cover B hB) hf

#print axioms leaf_cover
#print axioms rowRE_parent_cover
#print axioms rowRE_occurs_once
#print axioms afterOneRE_count
#print axioms raw139_from_47
end BB6.Agent14F0OneRENormalized
