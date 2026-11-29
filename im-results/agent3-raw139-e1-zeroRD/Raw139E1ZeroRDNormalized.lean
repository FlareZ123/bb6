import OneRENormalized
import FARCheck

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1ZeroRDNormalized
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedCertified19Finite
open BB6.Agent14F0OneRENormalized

def e1ZeroRD : PartialMachine := fromCodes [7,24,11,24,14,24,24,16,24,13,24,24]

theorem row_exact : leaf (1, ⟨false,true,3⟩) = e1ZeroRD :=
  sameTable_sound (by decide +kernel)

theorem e1_occurs_once : (afterOneRE.filter (fun p => sameTable p e1ZeroRD)).length = 1 := by
  decide +kernel

def afterE1ZeroRD : List PartialMachine := afterOneRE.filter (fun p => !(sameTable p e1ZeroRD))
theorem afterE1ZeroRD_count : afterE1ZeroRD.length = 46 := by decide +kernel

/-- The exact E1=0RD parent, once certified, removes one unique row from the
    source-accepted 47-row normalized complement. All other obligations remain. -/
theorem remaining_from_46 (B : Nat)
    (h19 : ∀ q ∈ sourceAcceptedNineteen, Cover (WeightedBound B) q)
    (he1 : Cover (WeightedBound B) e1ZeroRD)
    (h46 : ∀ p ∈ afterE1ZeroRD, Cover (WeightedBound B) p) :
    ∀ p ∈ remainingTables, Cover (WeightedBound B) p := by
  apply remaining_from_47 B h19
  intro p hp
  by_cases he : sameTable p e1ZeroRD = true
  · rw [sameTable_sound he]
    exact he1
  · apply h46
    exact List.mem_filter.mpr ⟨hp, by simp [he]⟩

theorem raw139_from_46 (B : Nat) (hB : 12488 ≤ B)
    (h19 : ∀ q ∈ sourceAcceptedNineteen, Cover (WeightedBound B) q)
    (he1 : Cover (WeightedBound B) e1ZeroRD)
    (h46 : ∀ p ∈ afterE1ZeroRD, Cover (WeightedBound B) p)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound B) (child r.1 r.2))
    (hrc : Cover (WeightedBound B) (leaf rowRC) → Cover (WeightedBound B) (child rowRC.1 rowRC.2))
    (hf : Cover (WeightedBound B) p7) : Cover (WeightedBound B) p0 := by
  apply raw139_from_47 B hB h19 _ ha hrc hf
  intro p hp
  by_cases he : sameTable p e1ZeroRD = true
  · rw [sameTable_sound he]
    exact he1
  · exact h46 p (List.mem_filter.mpr ⟨hp, by simp [he]⟩)

#print axioms row_exact
#print axioms e1_occurs_once
#print axioms afterE1ZeroRD_count
#print axioms remaining_from_46
#print axioms raw139_from_46
end BB6.Agent3Raw139E1ZeroRDNormalized
