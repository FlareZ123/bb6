# Raw34 D1=1RD C1=1RB: source-accepted Cover

> **2026-11-29 update:** original-source prepare accepted all four counter variants in run 46277567085; representative gate failed on discovery/Lean serialization mismatch. Fixed rightward frame/tail order and coefficient/constant order in 6c787ee1fe5e2fd6e8c5af9cc038869065a72a39. Corrected incremental run [46281174962](https://github.com/FlareZ123/bb6/actions/runs/46281174962) reuses exact source-matched objects. The complete parent passed the original-source gate in that run, including all representative children and root composition.


Parent codes [21,0,22,0,11,21,16,23,0,0,0,0], 25^6 completions. B1 first queried at ordinary step 8. Accepted `Cover (WeightedBound 431) parent`.

| B1 code | Plan nodes | Cap-300 residuals | Maximum ordinary finite halt bound |
|---|---:|---:|---:|
| 2 | 16326 | 204 | 81 |
| 6 | 17976 | 218 | 126 |
| 12 | 11151 | 101 | 88 |
| 14 | 21976 | 444 | 102 |
| 18 | 28201 | 714 | 173 |
| 24 | 15526 | 262 | 128 |

1943 capped leaves: FAR4/5/6 resolves 1879, exact symbolic pumps 58, extended oriented side cycles 2, manual binary counters 4. No uncategorized leaf in the candidate plan. Discovery is not a kernel-accepted cover.

The four binary-counter tables are given in Agent23C1OneRBCounter.lean. At step 14 the gate is state A, head-inclusive left 00, right encoding of [true]. A zero digit is 0000, one digit 0101, least-significant first. One gate step enters B, each carried one transfers four ones leftward in four steps, a 12-step fixed turnaround handles the first zero (or empty suffix), each reverse four-step block writes a zero digit, and one final step returns to A. The exact gate cost is 14+8k for k leading ones, and gate output is binary successor (arbitrary finite digit list). The return theorem was locally kernel-checked under copied exact transition/sweep definitions with propext and Quot.sound. The original-source bridges and assembled Cover passed run 46281174962.

Source: b2056ec6629532ccbd239f1fe83c5129c1a05288 (counter), aecd14a4797d6d32d694407fcc903e5fcf4b370e (complete representative generator), 61a7b4f2a30ce4248b026f061ca5113ea461d6eb (parent), f5589033203ec7dd5598a4bebcaec0226c36759b (existing manual dispatcher extended, target oneRB).

The parent splits B1 exhaustively: 6 representative children, E/F conjugates 7/13/19/25, 12 direct closed-control leaves, two oriented side leaves and one short halt. The source-accepted theorem is consumed in `Raw34D1RDLive7.lean` (conditional live-parent reducer, gate separate). No global upper-bound or exact-BB(6) claim.
