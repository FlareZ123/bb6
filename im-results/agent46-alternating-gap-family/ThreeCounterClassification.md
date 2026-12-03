# Complete autonomous three-clean-counter halt classification

**New paper-level exact finite-affine theorem; not Lean accepted and not a blank-root decision.** This extends the two-counter classification in [CounterCollision.md](CounterCollision.md) to all natural triples, including arbitrarily large counters and suffixes. The earlier theorem stopped whenever the two-counter computation needed to inspect its suffix. We now resolve an entire additional clean separator.

Let S be the common canonical section of the nine literal alternating-gap machines (see [README.md](README.md)). Write

    T(m,x,y;W) = 20 3^m 4 3^x 4 3^y 4 W,

where m,x,y are arbitrary natural numbers, and W is an arbitrary opaque finite gap word. Stop at the first variant-specific F0 query, F1 query, or instruction of the common scan/decoder that needs to inspect W (including whether it is empty). Then the first stopping event is F1 **if and only if** one of these rows holds:

| Middle x | Outer m | Inner y |
|---|---|---|
| 0 | 14 | 1 |
| 2 | 12 | any |
| 2 | 28 | 3 |
| 3 | 29 | 4 |
| 4 | 21 | any |
| 6 | 30 | any |
| 6 | 44 | 4 |
| 8 | 39 | any |
| 8 | 43,44 | >=1 |
| 8 | 52 | 3 |
| 10 | 48,52,53 | 0 |
| 11 | 0 | 2 |
| 11 | 57 | >=2 |
| 11 | 64 | 3 |
| 12 | >=65 | 2 |
| 12 | 65 | 4 |
| 13 | 2+9j (0<=j<=7), 17+9j (0<=j<=5), 68,69 | 2 |
| 13 | 66 | >=2 |
| 13 | 15 | 3 |
| 13 | 69 | 4 |
| 14 | 21+9j or 24+9j (0<=j<=5) | 2 |
| 15 | 75 | >=2 |
| 15 | 79,80 | 2 |
| 17 | 84,88,89 | >=3 |

All omitted triples have a first F0 or boundary, never an autonomous F1. In particular **x>=18 excludes autonomous halting for every m,y,W**. Only the previously known lifted cylinder (x,y)=(12,2), m>=65 has unbounded m. For the other rows m<=89. Some new cylinders have an intervening even return, e.g. (29,3,4) and (52,8,3), so classifying only the first odd phase would miss them. For example (21,4,y) halts after 60 live returns and 24,897 successful primitive moves for every y and W; (44,6,4) takes 257 live returns with one even output and 250,291 successful moves. The receipt gives exact return counts and affine successful primitive costs in every halting cell; add one for the undefined instruction if using that convention.

## Proof via exhaustive affine partition, not a numerical cutoff

[three-counter-affine.js](three-counter-affine.js) is a standalone extension of the existing common scan/decoder prefix checker. It represents every run length and accumulated cost by a vector of four integer coefficients, constant plus three independent natural parameters. The 1,820 initial cells partition the full natural cube: m=0..89 or m>=90, x=0..18 or x>=19, and y>=0. Every axis is represented by (b,k) meaning b+k*t, t>=0 (k=0 means singleton). The symbolic scan uses the same common no-F0 laws as prefix-affine.js. Run positivity is decided only when every coefficient is nonnegative and either the constant is strictly positive or all coefficients vanish. If the constant is zero and a slope is positive, partition that parameter into zero and positive. For parity, if any slope is odd, partition its parameter into even and odd. These two binary refinements are disjoint and exhaustive; no parameter assignment is discarded. Every other operation (addition, subtraction of a constant, fixed integer multiplication and parity-guarded halving) is exact. The opaque boundary stops immediately when the next operation needs unknown W. Thus a successful symbolic trace is a proof for every member of that cell, including arbitrary W, by induction on its returns. The test refuses negative or unsafe coefficients, unknown split types, or an unfinished trace. The maximum number of successful returns in a leaf is 402.

The completed tree contains 6,535 binary splits and 8,355 terminal cells: 6,703 boundary, 1,554 F0 and 98 F1. The accompanying [compact receipt](three-counter-affine-certificate.json) preserves all halt cells, with endpoints, costs and even counts. The executable also verifies the displayed closed-form table on **every** leaf: each axis is sampled at every member below its table-stability cap and at one member at or above the cap. The table's truth is constant in each coordinate beyond m=90, x=19, y=5, so this finite comparison is exhaustive on each affine cell, not a sampled guess. Run `node three-counter-affine.js` to reproduce; `--all` also emits every affine transfer endpoint and first stopping class. No original-source Lean check has been made; this theorem relies on the existing paper-level source section derivations.

## Relevance to the actual BB(6) problem

The classification is useful as a complete local decision oracle at three-clean-counter boundaries. It rules out all autonomous F1 possibilities in the unbounded middle-counter region, isolates the finite exceptional middle counters, and preserves exactly the extra bad cylinders which a proposed root invariant must exclude. For a longer clean word the same result applies before its remaining suffix is inspected. It is not a claim that the actual blank-root orbit avoids these rows, and F0 or boundary transfers are not nonhalting certificates. In particular this is not a claim that arbitrary leading 3^n can be ignored across even outputs: an even return inserts the leading run into the new first counter. A genuine inductive separator for the original blank orbit, including the F0 and boundary transfers, remains the necessary next step. No Canonical37 decrement or new champion bound follows.
