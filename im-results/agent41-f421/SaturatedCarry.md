# Saturated truncated carry and exact first parity barrier

**Status:** original-machine Lean theorem; F421 machine decision remains open. This removes the no-deletion restriction from truncated carry certificates, and gives an exact linear-pass computation of the first exceptional carry.

For a near-to-far row (p,q,e), e in {0,1} denotes its marker. Over k incoming principal carries, set v=min(k,p), t=floor((v+e)/2), and j=k-t. Its new row is (p-v,q+t,(v+e) mod 2); j carries enter the farther suffix. A spent unmarked row is a transparent Q ghost. A row is safe if q>=2, marked rows initially have positive p, and exhaustion p<=k implies (p+e) mod 2=0. The recursive plan requires zero outstanding carries beyond the list.

If H is the farther suffix's maximal safe budget, the exact maximal budget of the extended list is

- min(2H+e, H+floor((p+e)/2)) if p+e is even;
- min(2H+e, p-1) otherwise.

Start H=0 and fold from far to near. This formula accounts for arbitrary safe terminal deletions; it is not a fixed-width binary-counter approximation.

## Kernel results

- [F421SaturatedCarryPlan.lean](F421SaturatedCarryPlan.lean): the exact arithmetic plan, including exhausted Q ghosts. The single-decrement invariance theorem dec_plan and split prove the bounded plan corresponds to legal principal carry steps.
- [F421SaturatedCarry.lean](F421SaturatedCarry.lean): saturatedCarry executes any safe bounded plan in the original machine, leaving the entire uninspected suffix untouched.
- [F421SaturatedCapacity.lean](F421SaturatedCapacity.lean): safe_iff_le_max proves the one-pass capacity formula is necessary and sufficient for the regular plan.
- [F421SaturatedCompose.lean](F421SaturatedCompose.lean): safe_add and finish_add compose arbitrary safe blocks; maximal_endpoint proves the endpoint of maxSafe is well formed and cannot perform one more safe regular carry.
- [F421SaturatedBoundary.lean](F421SaturatedBoundary.lean): maximalCarryBoundary takes a well-formed arbitrary row list and an arbitrary untouched suffix. Either all marks are clear at the computed maximal endpoint, or an exact additional source carry creates at least one zero-P marked barrier. It includes the full machine word after the additional carry, including any remaining markers.

The proof allows arbitrary row counts, arbitrary natural run lengths, mixed markers, and simultaneous deletions. It does not assume any parity property of the authentic secondary endpoint. This makes the first failure of the flexible secondary drain a reachable symbolic boundary rather than an undefined arithmetic case. Crossing the new barrier and recovering an appropriate frame remain separate obligations. The theorem also does not claim that the regular safe budget is the maximum number of actual machine steps.

## Reproduction

Lean 4.36.0-rc2 (commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a). Original dependency source and compiled oleans were obtained from successful workflow run 46267541744, artifact 15313120725 (head b9315361443476c32afac07c4b3fdc7a9f53cb47). With that original closure on LEAN_PATH, compile the new modules in order: F421SaturatedCarryPlan, F421SaturatedCapacity, F421SaturatedCarry, F421SaturatedCompose, F421SaturatedBoundary. All principal theorem axiom reports are subsets of propext, Classical.choice, Quot.sound; no sorryAx. This is a local original-source check, not a new CI run.
