# Source-level canonical kernel for the six standard alternating-gap machines

The canonical map is now formally equivalent to the original repository machine semantics for F0 in {0RA,1RA,0RE,1LB,0RB,1LA}. This is a complete reduction, **not** a resolution of their authentic orbits. The other three variants (0LC,1LC,0LE) retain the paper-level maps and finite integer certificates.

## Accepted theorems

- [GapKernel.lean](GapKernel.lean): exact literal transition tables including F1 halt; root at C([2,0,2]) after 32 successful moves; terminating scanner and decoder; zero-padding extensionality; successful and failing canonical returns on arbitrary finite natural gap words with exact primitive counts.
- [GapSpan.lean](GapSpan.lean): direct symbolic physical-budget argument for monotone span and parity-dependent increments; no finite-language or numerical certificate trusted in this proof.
- [GapOrbit.lean](GapOrbit.lean): counted iteration, positive successful cost, root live/halting soundness, cumulative growth and permanent finite span fences.
- [GapSource.lean](GapSource.lean): full-table zipper/run equivalence and exact authentic-root halting/nonhalting equivalences `never_iff` and `halt_iff` in the repository's `NeverHalts` and `HaltsAfter` predicates. If the canonical iteration halts with cost t, the raw machine halts after 32+t successful steps, and conversely every raw halting count arises this way.

The pinned source acceptance is [run 47276131004](https://github.com/FlareZ123/bb6/actions/runs/47276131004), revision 1ddc8a3ee4c89df9791512417a286d67d9fa97dc, Lean 4.36.0-rc2, on unchanged original Frontier/Symmetry/RootShift/SparseZipper/SweepPumping definitions. No sorry or native_decide. The earlier kernel+span-only run [47275344294](https://github.com/FlareZ123/bb6/actions/runs/47275344294) passed independently. The intervening source run failed on index normalization; fixed in the accepted revision.

## Exact streaming transducer and independent certificate checking

- [GapRegular.lean](GapRegular.lean): two parity branches of a finite-control streaming transducer, exact on **arbitrary natural gap words** for all six variants. `scan_transducer`, `branch_sound`, and `branch_complete` prove agreement with the source canonical scanner and decoder; no JavaScript transition table is trusted. The proof checks a finite DFA safety witness and derives `root_certificate_never` directly from the raw-machine equivalence.
- [GapIndexed.lean](GapIndexed.lean): indexed finite product witness; edge checking by state lookup instead of a linear membership search. `indexed_root_never` proves raw nonhalting from root acceptance and the checked safety predicate. The separate `terminalClosed` permits genuine halts while requiring every successful return to stay in the DFA. `indexed_reach`, `disjoint_sound`, `root_exclusion`, and `iterate_liveReach` connect closure and checked product disjointness to every successful counted root iterate. Output overflow is distinguished from a rejected parity branch.
- [gap-indexed-certificate.js](gap-indexed-certificate.js): untrusted generator for the indexed product. The workflow regenerates a finite example from the 0RE depth-5 range and target union, then independently checks it using kernel `decide`, not `native_decide`. The pilot uses 35 range DFA states, 71 target DFA states, 241 closure product states and 100 disjoint product states. This establishes language exclusion, not root safety.

Pinned source acceptances: [run 47288317468](https://github.com/FlareZ123/bb6/actions/runs/47288317468) for GapRegular at 5a722a16407580e83119a8db8ec5826dddd9908f; [run 47289832392](https://github.com/FlareZ123/bb6/actions/runs/47289832392) for GapIndexed plus the checked exclusion example at 55720e0f8937048b1f90e7cc82ae41e8d135b173. The intermediate indexed run failed due to a match reduction in the counted iteration bridge; fixed before the successful run. No nonstandard axioms. The generic regular witness search remains unsolved; the larger 2,900-cell receipts in [DepthThreeRange.md](DepthThreeRange.md) are not individually Lean-checked.

## Consequence for root proofs

A proof that every finite iterate of the six executable canonical maps remains live now suffices directly for raw `NeverHalts`. A terminal iterate supplies the exact raw halting count, not merely a halting witness. The principal open obligation is establishing one of those alternatives at the authentic root; no machine decision or Canonical37 decrement follows solely from this reduction.

The paper-level [depth-three partition](DepthThreeFirstPhase.md), [span fences](SpanFence.md) and [inverse-even ancestry](InverseEven.md) are complementary. Their separate large JavaScript automata certificates are not thereby Lean-verified. 
