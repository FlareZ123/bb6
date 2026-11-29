import Raw41CanonicalCut
import Raw41New049Closed
import Raw41New054Closed
import Raw41New055Closed
import Raw41New094Closed
import Raw41New096Closed
import Raw41New112Closed

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent47Raw41
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47CanonicalFrontier BB6.Agent47CanonicalRefinement
open BB6.Agent31FourHoleRoster BB6.Agent50TNFPilot

/-- Six independently certified, distinct five-hole cylinders. This local
    removal acts on any compatible residual list; it need not replay an
    already-certified global roster. -/
def removeBoundarySix (xs : List (List Move × PartialMachine)) :=
  xs.filter fun e => !(sameTable e.2 Raw41New049_p ||
    sameTable e.2 Raw41New054_p ||
    sameTable e.2 Raw41New055_p ||
    sameTable e.2 Raw41New094_p ||
    sameTable e.2 Raw41New096_p ||
    sameTable e.2 Raw41New112_p)

theorem removeBoundarySix_sound (B : Nat) (hB : 604 ≤ B) (m : Machine)
    (xs : List (List Move × PartialMachine))
    (h : WeightedBound B m ∨ ∃ e ∈ xs, TNFQuotientCompatible e.2 m) :
    WeightedBound B m ∨ ∃ e ∈ removeBoundarySix xs, TNFQuotientCompatible e.2 m := by
  rcases h with hb | ⟨e,he,hq⟩
  · exact Or.inl hb
  · by_cases h049 : sameTable e.2 Raw41New049_p = true
    · exact Or.inl (fun k d hk hd =>
        Nat.le_trans (Raw41New049_bound m ((sameTable_sound h049) ▸ hq) k d hk hd) (by omega))
    · by_cases h054 : sameTable e.2 Raw41New054_p = true
      · exact Or.inl (fun k d hk hd =>
          Nat.le_trans (Raw41New054_bound m ((sameTable_sound h054) ▸ hq) k d hk hd) (by omega))
      · by_cases h055 : sameTable e.2 Raw41New055_p = true
        · exact Or.inl (fun k d hk hd =>
            Nat.le_trans (Raw41New055_bound m ((sameTable_sound h055) ▸ hq) k d hk hd) (by omega))
        · by_cases h094 : sameTable e.2 Raw41New094_p = true
          · exact Or.inl (fun k d hk hd =>
              Nat.le_trans (Raw41New094_bound m ((sameTable_sound h094) ▸ hq) k d hk hd) (by omega))
          · by_cases h096 : sameTable e.2 Raw41New096_p = true
            · exact Or.inl (fun k d hk hd =>
                Nat.le_trans (Raw41New096_bound m ((sameTable_sound h096) ▸ hq) k d hk hd) (by omega))
            · by_cases h112 : sameTable e.2 Raw41New112_p = true
              · exact Or.inl (fun k d hk hd =>
                  Nat.le_trans (Raw41New112_bound m ((sameTable_sound h112) ▸ hq) k d hk hd) (by omega))
              · exact Or.inr ⟨e,List.mem_filter.mpr
                ⟨he, by simp [removeBoundarySix, h049, h054, h055, h094, h096, h112]⟩,hq⟩

def boundarySixRemaining := removeBoundarySix canonicalRemaining
theorem boundary049_unique :
    (canonicalRemaining.filter fun e => sameTable e.2 Raw41New049_p).length = 1 := by decide +kernel
theorem boundary054_unique :
    (canonicalRemaining.filter fun e => sameTable e.2 Raw41New054_p).length = 1 := by decide +kernel
theorem boundary055_unique :
    (canonicalRemaining.filter fun e => sameTable e.2 Raw41New055_p).length = 1 := by decide +kernel
theorem boundary094_unique :
    (canonicalRemaining.filter fun e => sameTable e.2 Raw41New094_p).length = 1 := by decide +kernel
theorem boundary096_unique :
    (canonicalRemaining.filter fun e => sameTable e.2 Raw41New096_p).length = 1 := by decide +kernel
theorem boundary112_unique :
    (canonicalRemaining.filter fun e => sameTable e.2 Raw41New112_p).length = 1 := by decide +kernel
theorem boundarySix_count : boundarySixRemaining.length = 147 := by decide +kernel

theorem boundarySix_sound : ∀ m, TNFQuotientCompatible parent m →
    WeightedBound 604 m ∨ ∃ e ∈ boundarySixRemaining, TNFQuotientCompatible e.2 m := by
  intro m hm
  apply removeBoundarySix_sound 604 (by decide)
  rcases canonical_sound m hm with hb | h
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · exact Or.inr h

#print axioms removeBoundarySix_sound
#print axioms boundary049_unique
#print axioms boundary054_unique
#print axioms boundary055_unique
#print axioms boundary094_unique
#print axioms boundary096_unique
#print axioms boundary112_unique
#print axioms boundarySix_count
#print axioms boundarySix_sound
end BB6.Agent47Raw41
