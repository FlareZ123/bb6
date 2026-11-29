import Raw56E1LEThreeFull
import Raw56LE1RFComplete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent4Raw56.E1LE
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent48PrefixAudit BB6.Agent47PartialAudit BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot BB6.Agent31FourHoleRoster
open BB6.Agent1Raw56E1LE BB6.Agent11Raw56.E1LE

/-- Exact literal parent matching, independent of the discovery indices. -/
theorem eq1RF : BB6.Agent4Raw56.LE1RFPartial.p = one1RF :=
  sameTable_sound (by decide)

def remaining2 : List PartialMachine := [one0LA, one1RC]

theorem count2 : remaining2.length = 2 := rfl

/-- Consume the original-source 1RF Cover, leaving just two named E0 children. -/
theorem sound2_closed (m : Machine) (hm : TNFQuotientCompatible p m) :
    WeightedBound 1000000 m ∨
      ∃ q ∈ remaining2, TNFQuotientCompatible q m := by
  rcases sound3_closed m hm with hb | ⟨e, he, hq⟩
  · exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))
  · have he' : e.2 ∈ remaining3.map (fun e => e.2) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have h : e.2 ∈ [one0LA, one1RC, one1RF] :=
      remaining3_tables_perm.mem_iff.mp he'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h
    · exact Or.inr ⟨one0LA, by simp [remaining2], h ▸ hq⟩
    · exact Or.inr ⟨one1RC, by simp [remaining2], h ▸ hq⟩
    · exact Or.inl (BB6.Agent4Raw56.LE1RFComplete.complete m (eq1RF.symm ▸ (h ▸ hq)))

/-- The exact remaining premises needed for the entire E1=0LE cylinder.
    Both may use any common bound at least one million. -/
theorem cover_of_two (B : Nat) (hB : 1000000 ≤ B)
    (hLA : ∀ m, TNFQuotientCompatible one0LA m → WeightedBound B m)
    (hRC : ∀ m, TNFQuotientCompatible one1RC m → WeightedBound B m) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm
  rcases sound2_closed m (compatible_quotient hm) with hb | ⟨q, hq, hc⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · simp only [remaining2, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with h | h
    · exact hLA m (h ▸ hc)
    · exact hRC m (h ▸ hc)

#print axioms eq1RF
#print axioms count2
#print axioms sound2_closed
#print axioms cover_of_two
end BB6.Agent4Raw56.E1LE
