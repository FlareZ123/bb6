import H272Frontier
import H272WeightedLeaf

namespace H272EndpointCover
open BB6Coverage BB6.Agent47WeightedHalt
open BB6.Agent30H272 H272RankBound

theorem machine_eq : H272Frontier.machine = h272 := by
  have h : ∀ q : Fin 6, ∀ b : Bool, H272Frontier.machine (q,b) = h272 (q,b) := by decide +kernel
  funext s
  exact h s.1 s.2

/-- The only certificate-specific premise is endpoint reachability.
    No source-machine or primitive-cost premise remains. -/
theorem endpoint_cover
    (h : ∃ n r, Reach 6 1 haltA (haltA+3) n r)
    (B : Nat) (hb : 2^280 ≤ B) :
    Cover (WeightedBound B) (forgetHaltRows h272) := by
  obtain ⟨t,ht,hbound⟩ := H272Frontier.bounded_halt h
  rw [machine_eq] at ht
  apply (h272_cover_iff B).mpr
  intro k hk
  have he := halting_time_unique h272 k t hk ht
  omega

def endpoint_cut (h : ∃ n r, Reach 6 1 haltA (haltA+3) n r) :
    BB6.Agent46CanonicalCut.Cut :=
  .bounded (forgetHaltRows h272) (2^280)
    (endpoint_cover h _ (Nat.le_refl _)).sound

#print axioms machine_eq
#print axioms endpoint_cover
#print axioms endpoint_cut
end H272EndpointCover
