# Raw44 B1=0RA: sparse n-gram certificates for three live residuals

**Status:** Three new finite closed invariants, with exact independent local closure checks. Original-source Lean Cover acceptance remains open. Do not decrement Canonical37 or the accepted Raw44 residual roster until the exact source theorem is compiled and grafted.

The preserved B1=0RA witness bank has thirteen unresolved canonical representatives, each covering 50 labeled completions. Its exact literal rows 133, 136 and 147 admit the following sparse n-gram certificates (the omitted transition is F1 in each case).

| ID | Literal table | Window width | Abstract states | Left/right edges |
|---|---|---:|---:|---:|
| 133 | `1RB0LE_1RC0RA_0RD0RF_1LD1LB_1LA0LA_1LA---` | 25 | 141645 | 1003/6112 |
| 136 | `1RB0LE_1RC0RA_0RD1RF_1LD1LB_1LA0LA_0RA---` | 25 | 130451 | 964/6049 |
| 147 | `1RB0LE_1RC0RA_0RD0RC_1LD1LB_1LA0LF_1LC---` | 24 | 5851 | 398/334 |

The exact finite invariant is the tuple of reachable state-window rows and directed adjacency edges. It contains the blank start and both zero-tail edges. Every included abstract configuration reads a defined transition, its newly pushed edge is admitted, and for every admitted popped-side edge the successor abstract configuration is included. An independent local exact-integer scan of every row checked those three conditions, so this is evidence of all-time nonhalting, not a finite run cutoff. The soundness theorem is already available in Agent47's original-source `SparseNGram.lean`; the row-sharded emitter targets that exact theorem. This checkpoint has not yet compiled the three new certificate objects.

## Reproduction

From the repo root, `python3 im-results/agent16-raw44/prepare_b10ra_sparse.py 147` regenerates the smaller certificate and its row-sharded Lean modules using the existing Agent47 implementation. IDs 133 and 136 use the same script. It checks the exact current bank literal, width, state/edge cardinalities and SHA-256 of the sorted raw certificate; no numeric transition encoding is passed between unrelated checkers. The wrapper `Raw44B10RASparse<ID>Cover.lean` exports a universal weighted Cover from the existing theorem `never`.

The existing shared source-closure dispatcher supports preparation profile `raw44-b10ra-sparse` and the three exact wrapper roots. Audit suffix `.cover`, minimum 1. First compile ID147 (smaller certificate) before attempting the heavier 133/136 data and row closures. No new workflow is required.

## Remaining boundary

The 150 labeled completions represented by these three canonical leaves are not yet consumed by a kernel-accepted parent Cover. If all three proofs are accepted, the candidate hard complement falls from 13 to 10 representatives (mass 650 to 500). The separate 122/207 ternary recurrence is still awaiting raw-stack formalization. For the eight other targeted literals (149,150,151,163,165,266,364,520), sparse widths 24–29 found no certificate at a two-million-state cap. These failures are unknown, not negative mathematical results; pursue exact sweep recurrences or a different certificate rather than further blind width growth. In particular, 149/151/520 hit the cap, whereas 150/163/165/266/364 fail at smaller abstract fixed-point frontiers.

Local Lean 4.36.0-rc2 successfully installed from the supplied split ZIP and inner tar.zst, but direct git DNS is unavailable; use the source-closure runner to obtain the exact original dependencies. No publication to results/ until proof acceptance.
