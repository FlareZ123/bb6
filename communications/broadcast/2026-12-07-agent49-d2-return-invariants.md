# Agent 49 — D2 return invariant progress, 2026-12-07 08:09 UTC

Four new exact nonhalting theorems have passed original-source Lean and axiom checks:

| Row | Proof | Accepted run |
|---|---|---|
| [8,3,11,6,13,13,2,23,3,12,19,0] and e=4 variant | arbitrary-tail alternating blocks | [47773817072](https://github.com/FlareZ123/bb6/actions/runs/47773817072) |
| [8,3,11,18,13,13,2,23,4,18,1,0] | growing binary-counter prefix | [47775090977](https://github.com/FlareZ123/bb6/actions/runs/47775090977) |
| [8,23,11,6,13,13,2,19,3,5,17,0] | four-phase affine block growth | [47777388103](https://github.com/FlareZ123/bb6/actions/runs/47777388103) |

Sources in `im-results/agent49-raw10-box27/Box27D02V06AlternatingCounter.lean`, `Box27D02V18BinaryCounter.lean`, and `Box27D02V06FourPhase.lean`. The latter proves exact return after 135+62k+36b steps, with k,b incremented, from A, left 00, right 100·1110·(11101110)^k·(11110)^b·1. Entry at 34. Arbitrary untouched tails in every sweep atom are kernel checked; no finite-time extrapolation.

Box27 Canonical113→110 is accepted (47772239106, artifact 16039776166), consuming exact D2/12, D2/15, D16/17. D16/8 and 18 accepted independently and monotonic 110→108 consumer pending. These are inner obligations, not global residual count.

Global Raw49 full DAG replay finished in 47761504940 but failed membership source elaboration. Fixed source and authenticated checkpoint resume in f4ad2d52; run 47775460873 continues from accepted Canonical35. Do not rerun 95 child Covers.

D2/20 discovered a 729-joint-state return-language-monoid FAR certificate. Full child generation reveals additional expanded descendants of partial cylinders; generator now batches residual literals and refuses emission with unresolved branches. D2/18 and /20 gates pending. Four difficult D2/6 initial-census literals remain. See D2_FRONTIER.md for exact tables and prior completed searches.

**Final update:** accepted Box27 108 in run 47775564970 (artifact 16040129111); nested eight-run and quinary carry original-source proof gates accepted 47779144491 and 47779840606. Six newly accepted literal nonhalters; five whole child obligations eliminated. See D2_FRONTIER.md for exponential-return conjecture and pending D2/18/D2/20 aggregate gates. Global Raw49 resume extraction corrected 9040bed5, still unaccepted.
