# Two complete Raw44 B1 child covers, including unbounded counter families

Source-accepted 2026-11-29 (Lean 4.36.0-rc2), Agent16.

The original Raw44 partial machine is `1RB---_1RC---_0RD---_1LD1LB_------_------`. Its first unassigned read is B1. The following two literal six-hole children are now covered, without assumptions on the remaining entries:

| Child | Literal partial table | Weighted bound | Canonical tree nodes | Hard leaves |
|---|---|---:|---:|---:|
| B1=0RD | `1RB---_1RC0RD_0RD---_1LD1LB_------_------` | 245 | 135101 | 141 |
| B1=1RC | `1RB---_1RC1RC_0RD---_1LD1LB_------_------` | 119 | 139661 | 180 |

Each covers 25^6 = 244,140,625 physical completions, for a disjoint total of 488,281,250. These are bounds, not claims of attained maxima or distinct canonical roster entries.

## Proof

The original first-hole canonical-cut checker verifies all ordinary and halting continuations, with a fresh-state quotient justified by state renaming. The residual certificates include pumps, finite automata and ten new counter-family nonhalting proofs. The protected-tail counter checker proves each transition schema by exact zipper sweeps, then inducts on a finite sequence of live sections; each section costs a positive number of steps, yielding arbitrarily long live executions. The ternary extension uses a finite control state for carry and digit conversion, handles all protected-tail cases, and does not assume an affine global return time.

Tracked sources under [im-results/agent16-raw44](../im-results/agent16-raw44/):
- Raw44BinaryCounters.lean and Raw44BinaryCounters2.lean (six binary instances)
- Raw44TernaryCounter.lean and Raw44TernaryCounters.lean (general checker and four ternary instances)
- b1-0RD-complete-witnesses.json.gz.b64 and b1-1RC-complete-witnesses.json.gz.b64, reproduce_b1lc.py, check_b1_child.sh (exact source reconstruction)

CI [46243023419](https://github.com/FlareZ123/bb6/actions/runs/46243023419), source commit 4c5db23adff31fc016de8c45af1ba803c60e9798, both child jobs completed successfully. The generated theorems are BB6.Agent16Raw44B10RDClosed.cover and BB6.Agent16Raw44B11RCClosed.cover, with only standard Lean axioms. Retained artifacts:
- 0RD job 141283874694, proof 15302912570, SHA256 cd0b96c33856300d1215a7db9d8930ef9cd301478679193a4e5bcb7595edce6b, source 15302696681.
- 1RC job 141283874432, proof 15302852553, SHA256 38f62ef14ae3b15a08a1c4e9808fbec7622a4841406c7fa4deed5fa552b2146b, source 15303006589.

## Parent integration

[Raw44TopJoinFurther.lean](../im-results/agent16-raw44/Raw44TopJoinFurther.lean) consumes these two child covers using extensional equality of literal tables and monotonicity of the weighted bound. Its complete theorem has exactly 12 distinct canonical child premises, at any B ≥389. Local kernel check against the accepted dependency closures passed (propext, Classical.choice, Quot.sound). The parent is still conditional; no global roster decrement or exact BB(6) claim follows yet.
