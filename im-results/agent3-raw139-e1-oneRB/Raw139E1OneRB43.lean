import Raw139E1ZeroRD44
import Raw139E1OneRBC1Split

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent3Raw139E1OneRB43
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay
open BB6.Agent14Raw139Core
open BB6.Agent14Raw139NormalizedCertified20Finite
open BB6.Agent14F0BothNormalized
open BB6.Agent3Raw139E1ZeroRD44

def targetRB : PartialMachine := BB6.Agent3Raw139E1OneRBC1Split.parent

theorem target_is_row :
    sameTable (leaf (1, ⟨true,true,1⟩)) targetRB = true := by
  decide +kernel

theorem target_occurs_once :
    (afterE1.filter (fun p => sameTable p targetRB)).length = 1 := by
  decide +kernel

def afterE1RB : List PartialMachine :=
  afterE1.filter (fun p => !(sameTable p targetRB))

theorem afterE1RB_count : afterE1RB.length = 43 := by
  decide +kernel

/-- Local receiving interface. The E1=1RB full Cover is an explicit
    hypothesis until the entire seventeen-bank composition is accepted. -/
theorem raw139_from_43 (B : Nat) (hB : 1191389403583 ≤ B)
    (h20 : ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound B) q)
    (hTargetRD : Cover (WeightedBound B) target)
    (hTargetRB : Cover (WeightedBound B) targetRB)
    (h43 : ∀ p ∈ afterE1RB, Cover (WeightedBound B) p)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound B) (child r.1 r.2))
    (hf : Cover (WeightedBound B) p7) :
    Cover (WeightedBound B) p0 := by
  apply raw139_from_44 B hB h20 hTargetRD _ ha hf
  intro p hp
  by_cases he : sameTable p targetRB = true
  · rw [sameTable_sound he]
    exact hTargetRB
  · exact h43 p (List.mem_filter.mpr ⟨hp, by simp [he]⟩)

theorem raw139_from_43_smallRB (B : Nat) (hB : 1191389403583 ≤ B)
    (h20 : ∀ q ∈ sourceAcceptedTwenty, Cover (WeightedBound B) q)
    (hTargetRD : Cover (WeightedBound B) target)
    (hTargetRB : Cover (WeightedBound 1048576) targetRB)
    (h43 : ∀ p ∈ afterE1RB, Cover (WeightedBound B) p)
    (ha : ∀ r ∈ acceptedRows, Cover (WeightedBound B) (child r.1 r.2))
    (hf : Cover (WeightedBound B) p7) :
    Cover (WeightedBound B) p0 :=
  raw139_from_43 B hB h20 hTargetRD
    (BB6.Agent3Raw139E1OneRBC1Split.lift_cover
      (Nat.le_trans (by decide : 1048576 ≤ 1191389403583) hB) hTargetRB) h43 ha hf

#print axioms target_is_row
#print axioms target_occurs_once
#print axioms afterE1RB_count
#print axioms raw139_from_43_smallRB
end BB6.Agent3Raw139E1OneRB43
