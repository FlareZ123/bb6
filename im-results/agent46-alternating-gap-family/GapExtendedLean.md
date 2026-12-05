# Exact counted source interface for the three defect/LC machines

The earlier six-standard-variant proof stack is now extended to the remaining three machines: 1LC/H197, 0LC/H082, and 0LE/H281. The new modules import the existing repository's GapKernel; no definition in the established raw semantics is changed. Local Lean 4.36.0-rc2 accepted the new modules against exact dependency slices of Frontier, RootShift, SparseZipper, SweepPumping and GapKernel (not the full repository import closure). Every printed theorem uses only standard Lean axioms (propext, Quot.sound, Classical.choice), no sorry or native_decide.

* GapExtendedKernel.lean: all literal arbitrary-tail primitive macros, finite separator/run types, total scanner. Its decreasing measure is 2*physical span + phase level, since 0LE can normalize a gap without reducing list length. All right run lengths are bounded by 3 (first A0 run by 4); the first-run/extra-separator validity invariant is proved.
* GapExtendedDecoder.lean: exact pair/finish counts, including the synthetic run after a double separator; arbitrary finite input, exact root and halting query.
* GapExtendedSpan.lean: a physical-mass accounting proof gives span(H) >= span(G)+3 for every successful return.
* GapExtendedClock.lean: weighted charge 9b-6 for a single separator before a run of length b, 9b+9 for a double separator. Finite phase potentials give conservative uniform c <= 7s+44 (both return and halt). The sharper paper transducer bound remains in GapClockExtended.md; the new proof does not depend on that transducer.
* GapExtendedOrbit.lean: counted iterate, exact raw-zipper halt and live statements, span growth, and quadratic potential Q(s)=7s^2+67s. Q(s+3)-Q(s)=6(7s+44). Root span 7 has Q=812.
* GapExtendedSource.lean: exact halting-time equivalence and never_iff using the original raw interface; raw_halt_span_bound says any authentic halt with score B=n+1, including the final undefined query, has final canonical span s satisfying 6B+614 <= Q(s+3). bounded_halt_span_score directly proves DecidedBelow B for a bound B if one proves a sufficient authentic halt span cutoff t with Q(t+3)<=6B+614. This is a new formal reduction, not a completed cutoff, root verdict or coverage decrement.

The exact kernel and proof stack are local-check artifacts until the full repository import closure is checked. The original source-accepted six-standard proof remains unchanged. Do not equate any finite replay, prepared halt, or conditional weighted theorem with a discharged literal.

## Reproduce

Use the repository's existing original dependency files, copy the six GapExtended*.lean modules and GapKernel.lean into the same Lean path, compile dependencies in Frontier, Symmetry, RootShift, SparseZipper, SweepPumping, GapKernel order, then GapExtendedKernel, GapExtendedDecoder, GapExtendedSpan, GapExtendedClock, GapExtendedOrbit, GapExtendedSource, using Lean 4.36.0-rc2. The new workflow is a path-triggered source-closure check for this proof stack only.

## Full repository source acceptance

The path-triggered GitHub Actions source closure passed in [run 47584689695](https://github.com/FlareZ123/bb6/actions/runs/47584689695), at commit `fbbc56ce1a2faa80f2607d77f24a551ff36fa643`. This supersedes any earlier pending-source status in this note. No literal decision or frontier decrement follows.
