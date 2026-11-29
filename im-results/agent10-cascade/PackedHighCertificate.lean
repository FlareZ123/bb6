import HighWordShield

namespace CascadePeriodic

/-- Balanced decoding of little-endian 16-bit reset tokens (low byte a,
    high byte level increment). The fuel is the logarithm of the leaf budget.
    Decoder correctness is not a trusted premise: checkHighBlock_sound
    checks the resulting tree regardless of how the input was generated. -/
def decodePacked : Nat → Nat → Nat → HighCert
  | 0, n, c => if n=0 then .empty else .atom (c%256) ((c/256)%256)
  | fuel+1, n, c =>
    if n=0 then .empty else
      let left := min n (2^fuel)
      let radix := 2^(16*left)
      .branch (decodePacked fuel left (c%radix))
        (decodePacked fuel (n-left) (c/radix))

/-- Only kernel-computed checkHighBlock equality is needed for a packed block.
    The untrusted generator supplies the exact endpoint, not a proof axiom. -/
theorem packed_path (fuel count code h k n u : Nat)
    (hc : checkHighBlock h k (decodePacked fuel count code) = some (n,u)) :
    CascadeResetShield.Path CascadeResetShield.Edge h u :=
  (checkHighBlock_sound _ _ _ _ _ hc).toShield

/-- One exact fallback edge, for a source too close to a dyadic seam for
    the fixed-width high interval to certify. -/
theorem exact_fallback_path (h k t u : Nat)
    (hc : CascadeResetShield.nextAt h k t = some u) :
    CascadeResetShield.Path CascadeResetShield.Edge h u :=
  .step (CascadeResetShield.nextAt_sound _ _ _ _ hc) (.refl _)

/-- A single kernel-checked increasing path suffices to exclude all fatal
    indices below its endpoint, at every possible path length. -/
theorem source_fatal_exclusion_of_path (z N : Nat)
    (hp : CascadeResetShield.Path CascadeResetShield.Edge 2 z)
    (hz : CascadeResetShield.fatal N < z)
    (j : Nat) (hj : j≤N) :
    ¬ CascadeSweep.ReachC (2,0) (4*2^j-j-4,0) := by
  intro hr
  exact CascadeResetShield.bounded_fatal_exclusion
    CascadeResetShield.edge_deterministic CascadeResetShield.edge_strict
    (fun _ _ e => e) N z hp hz j hj
    (sourceChain_toShield ((CascadeResetInverse.root_reset_chain_iff _).mp hr))

#print axioms packed_path
#print axioms exact_fallback_path
#print axioms source_fatal_exclusion_of_path
end CascadePeriodic
