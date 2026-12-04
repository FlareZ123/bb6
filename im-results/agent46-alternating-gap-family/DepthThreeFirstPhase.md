# Complete clean depth-three first-phase classification

This is an exact paper-level canonical-section theorem for all nine literal machines, not a verdict on their blank starts. Put

    E(m,x,y,z) = 20 3^m 4 3^x 4 3^y 4 3^z 2

for arbitrary natural counters. The first phase means the trajectory through odd outputs up to its first even output or F1 query, or an infinite odd trajectory.

## Complete partition

For m>M use the explicit signed-lift classification in [DoubleRayWrapper.md](DoubleRayWrapper.md), including its three correlated halt families and two ray inequalities. For m<=M use the cells in the following certificates. Each counter pair [n,false] means exactly n; [n,true] means every integer >=n. The cells of either kind are disjoint, and the complement of the halt and ray cells has a finite first even.

| F0 | M | Nonempty layers | Halt cells | Ray cells |
|---|---:|---:|---:|---:|
| 0RA | 301 | 800 | 1369 | 29 |
| 1RA | 301 | 800 | 1371 | 31 |
| 0RE | 301 | 800 | 1381 | 31 |
| 1LB | 301 | 800 | 1381 | 32 |
| 0LE | 301 | 800 | 1925 | 93 |
| 0LC | 301 | 807 | 6392 | 145 |
| 1LC | 304 | 830 | 5624 | 616 |
| 0RB | 471 | 1315 | 3285 | 2037 |
| 1LA | 471 | 1315 | 3342 | 3976 |
| Total | | | 26070 | 6990 |

Receipts: [0RA](depth-three-0RA-certificate.json), [1RA](depth-three-1RA-certificate.json), [0RE](depth-three-0RE-certificate.json), [1LB](depth-three-1LB-certificate.json), [0LE](depth-three-0LE-certificate.json), [0LC](depth-three-0LC-certificate.json), [1LC](depth-three-1LC-certificate.json), [0RB](depth-three-0RB-certificate.json), [1LA](depth-three-1LA-certificate.json).

## Why the bounded computation is exhaustive

The exact initial DFA accepts all four-counter words above with the sole outer bound m<=M. The alphabet 0..15 is exact, with overflow rejected, not clamped. Each layer removes the normalized infinite odd ray 20 and the independently proved finite-even family 20 3*20. For the latter, the common five-return law subtracts 2 from the counter until one of 2020 or 20320, which have finite even outcomes. All other words propagate through the exact normalized odd image transducer. This safe-family absorption is essential: 0RB and 1LA reach single-wrapper words with unbounded first-even time; naive finite-layer exhaustion without absorption fails.

The image languages exhaust in the stated number of layers. Backward propagation over the stored layers, using the exact halt language and the exact ray preimages, gives H and R. Their intersection is checked empty. Unary parameter walks check eventual period one and explicitly include the infinite tails, so no numerical bound is imposed on x,y,z. The same proof applies to the seven earlier receipts (whose image computations already exhausted before adding the safe-family stop).

Reproduce any receipt using `node depth-three-first-phase.js VARIANT`. The two last receipts were computed with the safe absorption, not assumed by analogy to other variants. The bounded and unbounded domains partition all naturals, and the unbounded theorem needs no assumption on inner funding. This completes the depth-three prepared-word question.

## Remaining root problem

Prepared halting cells are not authentic blank-start halts. The earlier depth-two ancestry theorem and bounded autonomous three-counter ancestry theorem do not cover the entire depth-three partition. In particular, the lifted depth-two cells with arbitrary large m, the two-counter correlated families, and the bounded-outer cells with unbounded inner suffixes still need authentic ancestry exclusion. Neither the global source-machine decision nor a Canonical37 decrement is claimed.
