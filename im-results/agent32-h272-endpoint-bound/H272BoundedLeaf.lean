import H272WeightedLeaf

/-! Endpoint-only bounded halt consumer. Proof source candidate, uncompiled.
The existential premise must be discharged by an authentic source proof.
No exact-count replay or extraction of a numerical halting witness is needed. -/
namespace BB6.Agent32H272Endpoint
open BB6Coverage BB6.Agent30H272
open BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
open BB6.Agent8TNFPath BB6.Agent19HardRoot

theorem cover_of_bounded_halt
    (h : ∃ k, HaltsAfter h272 k ∧ k + 2 ≤ 2^270)
    (B : Nat) (hB : 2^270 ≤ B) :
    Cover (WeightedBound B) (forgetHaltRows h272) := by
  rw [h272_cover_iff]
  intro j hj
  obtain ⟨k, hk, hb⟩ := h
  have he := halting_time_unique h272 j k hj hk
  omega

def boundedCut (h : ∃ k, HaltsAfter h272 k ∧ k + 2 ≤ 2^270) :
    BB6.Agent46CanonicalCut.Cut :=
  .bounded (forgetHaltRows h272) (2^270)
    (cover_of_bounded_halt h _ (Nat.le_refl _)).sound

theorem boundedCut_check (h : ∃ k, HaltsAfter h272 k ∧ k + 2 ≤ 2^270)
    (B : Nat) (hb : 2^270 ≤ B) :
    BB6.Agent46CanonicalCut.check B (forgetHaltRows h272) 6 (boundedCut h) = true := by
  have ht : BB6.Agent31ThreeHole.tableOK (forgetHaltRows h272) (forgetHaltRows h272) = true := by decide +kernel
  simp [boundedCut, BB6.Agent46CanonicalCut.check, ht, hb]

#print axioms cover_of_bounded_halt
#print axioms boundedCut
#print axioms boundedCut_check
end BB6.Agent32H272Endpoint
