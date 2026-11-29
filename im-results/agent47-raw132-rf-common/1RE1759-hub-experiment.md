# Residual 1RE/1759: exponential hub recurrence (computational conjecture)

**Classification:** intermediate computational discovery only. No universal nonhalting theorem is claimed yet.

## Exact residual

The one-hole partial machine is

| State | Read 0 | Read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 1RC |
| C | 0RD | 1RF |
| D | 0RE | 1LA |
| E | 1LD | 1RE |
| F | 0LA | **undefined** |

The undefined transition is F1. If the blank-tape run ever reaches F1, the completion assigning HALT there is a halting six-state machine, with score one more than the number of transitions already executed. Conversely, if F1 is proved unreachable, every completion of this cylinder is nonhalting.

## Observed hub family

After 41 steps from blank, the machine reaches state F scanning a blank cell immediately to the right of a contiguous block of seven ones. More generally, the observed F configurations from hub index (n\geq1) have:

- state F;
- current cell blank, with the entire right tail blank;
- exactly (2n+5) ones immediately to the left of the head;
- absolute head position (n+6), with the one-block occupying positions (1-n,\ldots,n+5).

In the repository's (Z0=\langle state,L,R\rangle) convention this is the candidate family
[
H(n)=\langle 5,\;[false]\mathbin{++}\operatorname{replicate}(2n+5,true),\;[]\rangle.
]

The first observed hub times are:

| n | Steps from blank |
|---:|---:|
| 1 | 41 |
| 2 | 154 |
| 3 | 369 |
| 4 | 782 |
| 5 | 1,585 |
| 6 | 3,162 |
| 7 | 6,281 |
| 8 | 12,478 |
| 9 | 24,825 |
| 10 | 49,466 |
| 11 | 98,689 |
| 12 | 197,070 |
| 13 | 393,761 |
| 14 | 787,066 |
| 15 | 1,573,593 |

These observations fit the exact candidate formula
[
T(n)=48\cdot2^n+3n^2+8n-66,
]
equivalently
[
T(n+1)-T(n)=48\cdot2^n+6n+11.
]
This is an empirical recurrence inferred from the observed hub sequence, not yet a proved theorem.

Two further observations over the first 2,000,000 transitions:

1. Every visit to F scanned blank; F1 was never queried.
2. Every visit to C1 was at the rightmost 1. Since C1 writes 1 and moves right into F, this explains the observed F0 visits.

## Reproduction

Run:

```sh
node im-results/agent47-raw132-rf-common/simulate_1re1759.js
```

An optional first argument changes the simulation horizon. The script checks the hub shape and formula at every observed hub, checks the C1/rightmost-one property, and stops if F1 is reached. Its output is empirical evidence only.

## Formal target

The useful theorem is not merely the finite simulation. Prove a Lean macro-growth lemma of the form
[
\operatorname{run0}(table,\,48\cdot2^n+6n+11,\,H(n))
=\operatorname{some}(H(n+1))
\qquad(n\geq1),
]
or any positive-length run from (H(n)) to (H(n+1)). Together with the 41-step base path from blank, this would establish arbitrarily long defined runs and hence prove F1 unreachable. The exact step formula is optional if a simpler inductive macro is found.

The observed exponential time suggests a self-extending counter. The next proof attempt should identify the intermediate tape grammar or recursive sweep decomposition responsible for the (2^n) term; do not mistake the 2-million-step experiment for a proof of nonhalting.
