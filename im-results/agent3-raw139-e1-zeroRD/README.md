# Raw139 D1=0LE / E1=0RD exact parent closure

Parent: `[7,24,11,24,14,24,24,16,24,13,24,24]`. The first unassigned transition is D0 at time 5. The complete ordinary-code partition has 24 children plus the halt alternative.

**Current status:** the original Lean source checker has accepted the conditional [five-residual join](Raw139E1ZeroRDD0Five.lean), [run 46299979788](https://github.com/FlareZ123/bb6/actions/runs/46299979788). All five remaining child Covers now have successful original-source compilation and standard-axiom audits (runs 46300531348, 46300536270, 46301467429, 46301472259 and 46301476989; exact artifact digests are in [D0CompleteBanks.md](D0CompleteBanks.md)). The full 19-artifact parent source-closure consumer is implemented and dispatched as [run 46310206166](https://github.com/FlareZ123/bb6/actions/runs/46310206166); the complete parent Cover is not yet accepted. The [normalized membership bridge](Raw139E1ZeroRDNormalized.lean) is locally kernel-checked against Agent14's accepted 47-row interface: one unique row can be removed once this exact parent Cover is supplied.

See [D0CompleteBanks.md](D0CompleteBanks.md) for producer artifacts, candidate bounds, and reproduction; [D0LF1TwoExceptionSpine.md](D0LF1TwoExceptionSpine.md) and [D0OneRF.md](D0OneRF.md) describe the two largest previously source-accepted child closures. The other accepted child artifacts are pinned by [consume-e1-d0-banks.py](consume-e1-d0-banks.py).

No global Canonical roster reduction or BB(6) upper bound is claimed. All unresolved source-check obligations remain explicit.
