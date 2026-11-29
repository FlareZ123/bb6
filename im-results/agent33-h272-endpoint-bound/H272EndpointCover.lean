import H272Frontier
import WeightedNonhaltLeafAdapter

namespace H272EndpointCover
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt H272RankBound

abbrev h272 : Machine := H272Frontier.machine

theorem halt_row : h272 (3,true) = none := by decide +kernel

theorem ordinary_rows : ∀ s : Slot, s ≠ (3,true) → ∃ mv, h272 s = some mv := by
  have h : ∀ q : Fin 6, ∀ b : Bool, (q,b) ≠ (3,true) →
      (h272 (q,b)).isSome = true := by decide +kernel
  intro s hs
  have hh := h s.1 s.2 hs
  cases hm : h272 s with
  | none => simp [hm] at hh
  | some mv => exact ⟨mv,rfl⟩

theorem delay_bound : ∀ d ∈ delays (zeroNext h272) 0, d ≤ 1 := by
  have he : delays (zeroNext h272) 0 = [0,1] := by decide +kernel
  rw [he]
  simp

/-- The only certificate-specific premise is endpoint reachability.
    No source-machine or primitive-cost premise remains. -/
theorem endpoint_weighted
    (h : ∃ n r, Reach 6 1 haltA (haltA+3) n r)
    (B : Nat) (hb : 2^280 ≤ B) :
    WeightedBound B h272 := by
  obtain ⟨t,ht,hbound⟩ := H272Frontier.bounded_halt h
  intro k d hk hd
  have he := halting_time_unique h272 k t hk ht
  have hdelay := delay_bound d hd
  omega

/-- Direct weighted cylinder closure, avoiding the unrelated generated
    canonical coverage tree in HardRootCore's import chain. -/
theorem endpoint_cover
    (h : ∃ n r, Reach 6 1 haltA (haltA+3) n r)
    (B : Nat) (hb : 2^280 ≤ B) :
    Cover (WeightedBound B) (forgetHaltRows h272) := by
  apply Cover.leaf
  intro m hc
  cases hm : m (3,true) with
  | none =>
    have he : m = h272 := by
      funext s
      by_cases hs : s = (3,true)
      · subst s
        exact hm.trans halt_row.symm
      · obtain ⟨mv,hv⟩ := ordinary_rows s hs
        exact (hc s _ (by simp [forgetHaltRows,hv])).trans hv.symm
    rw [he]
    exact endpoint_weighted h B hb
  | some mv =>
    apply weighted_never
    apply all_ordinary_never
    intro s
    by_cases hs : s = (3,true)
    · subst s
      exact ⟨mv,hm⟩
    · obtain ⟨v,hv⟩ := ordinary_rows s hs
      exact ⟨v,hc s _ (by simp [forgetHaltRows,hv])⟩

#print axioms halt_row
#print axioms ordinary_rows
#print axioms delay_bound
#print axioms endpoint_weighted
#print axioms endpoint_cover
end H272EndpointCover
