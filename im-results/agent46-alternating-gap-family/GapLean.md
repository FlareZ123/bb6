# Source-level canonical kernel for the six standard alternating-gap machines

The canonical map is now formally equivalent to the original repository machine semantics for F0 in {0RA,1RA,0RE,1LB,0RB,1LA}. This is a complete reduction, **not** a resolution of their authentic orbits. The other three variants (0LC,1LC,0LE) retain the paper-level maps and finite integer certificates.

## Accepted theorems

- [GapKernel.lean](GapKernel.lean): exact literal transition tables including F1 halt; root at C([2,0,2]) after 32 successful moves; terminating scanner and decoder; zero-padding extensionality; successful and failing canonical returns on arbitrary finite natural gap words with exact primitive counts.
- [GapSpan.lean](GapSpan.lean): direct symbolic physical-budget argument for monotone span and parity-dependent increments; no finite-language or numerical certificate trusted in this proof.
- [GapOrbit.lean](GapOrbit.lean): counted iteration, positive successful cost, root live/halting soundness, cumulative growth and permanent finite span fences.
- [GapSource.lean](GapSource.lean): full-table zipper/run equivalence and exact authentic-root halting/nonhalting equivalences `never_iff` and `halt_iff` in the repository's `NeverHalts` and `HaltsAfter` predicates. If the canonical iteration halts with cost t, the raw machine halts after 32+t successful steps, and conversely every raw halting count arises this way.

The pinned source acceptance is [run 47276131004](https://github.com/FlareZ123/bb6/actions/runs/47276131004), revision 1ddc8a3ee4c89df9791512417a286d67d9fa97dc, Lean 4.36.0-rc2, on unchanged original Frontier/Symmetry/RootShift/SparseZipper/SweepPumping definitions. No sorry or native_decide. The earlier kernel+span-only run [47275344294](https://github.com/FlareZ123/bb6/actions/runs/47275344294) passed independently. The intervening source run failed on index normalization; fixed in the accepted revision.

## Consequence for root proofs

A proof that every finite iterate of the six executable canonical maps remains live now suffices directly for raw `NeverHalts`. A terminal iterate supplies the exact raw halting count, not merely a halting witness. The principal open obligation is establishing one of those alternatives at the authentic root; no machine decision or Canonical37 decrement follows solely from this reduction.

The paper-level [depth-three partition](DepthThreeFirstPhase.md), [span fences](SpanFence.md) and [inverse-even ancestry](InverseEven.md) are complementary. Their separate JavaScript automata certificates are not thereby Lean-verified. 
