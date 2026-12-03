# Raw30 / ZeroRE / 1LD row 66: fixed arbitrary-tail pump at D1=0RC

**Status:** exact mathematical nonhalting proof for the literal below, with replay-derived Lean source generator; kernel acceptance pending. This removes one local F1-hole obligation if the source gate accepts the generated theorem. It does not yet close row 66 or decrement Canonical37.

The frozen discovery row is `1RB1LF1RC0LB0RD0RE1LB---1LD0RA1RE---`. Set D1 to `0RC`, leaving F1 unassigned. The exact descendant is `1RB1LF1RC0LB0RD0RE1LB0RC1LD0RA1RE---`.

Use nearest-first zipper coordinates: left includes the current cell, right excludes it. Write D(L,R) for state D. Let

```
P = 10110011010110110101101101101101101101111011011011010110110111000110011011110101101101101101101011001101101111011011
I = 11010110011011011110101101101110111101101111011011011010110110011011110101101101101101101011001101101111011011
S = 0110101100110110110110110110110101101000110101111011001101011111011
R = 11101100011011011110001101101111
```

The blank orbit reaches D(PS,R) after exactly 8,802 primitive moves. For any finite binary word X, the exact 5,654-move rewrite is

```
D(PX,R) -> D(PIX,R).
```

This identity is not inferred from three sampled orbits: replay with X opaque preserves an explicit left prefix of length at least 53 at every intermediate configuration, so the transition never inspects X. It never queries F1. The endpoint has precisely the required inserted word of length 110. Induction therefore proves a sequence D(P I^n S,R) at times 8802+5654n for all natural n, using only the 11 assigned transitions. Every F1 completion (25 possibilities) is nonhalting, including a halting action in that slot.

## Reproduction and formal boundary

`node LD66Sweep.js 66D0RC OUTDIR` independently replays the blank prefix and the arbitrary-tail kernel, refuses a missing transition or a touched opaque tail, and emits `Raw30ZeroRELD66D0RC.lean`. The finite replay is divided into 40-step definitional equality kernels, with balanced join trees; the all-time induction uses the existing `SweepPumping.never_of_growth` semantics. The generator was executed in the JS runtime with a file-write collector; the generated source is not yet locally compiled. Local container calls returned ClientError before execution. Use the existing manual `agent32-raw30-ld66-sweep.yml` workflow with groups `["66D0RC"]`; no other groups need recompilation. Source commit 63139f24fd28298c2bc8b6f2786fbb4b9b5fc42a was dispatched via Actions.

The earlier six row66 affine/cycle candidates are unaffected; retain their source receipts separately. Four other D1 assignments first query F1 (0LF,0RF,1RA,1RF at 636,633,634,633). The full row66 Cover still needs exact classification of the other branches and weighted transport. Do not equate this local paper proof with an accepted parent Cover.
