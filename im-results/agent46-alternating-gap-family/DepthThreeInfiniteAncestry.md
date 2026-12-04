# Infinite depth-three halt-cell ancestry (0RE)

For F0=0RE, every one of the 110 nonsingleton prepared clean depth-three first-phase halting cells whose outer counter m is in 0..81 is disjoint from the authentic even-boundary orbit. Each cell has at least one independently unbounded inner counter. This supplements the all-variant singleton span fences.

Write E for the even-boundary language, O for the odd-boundary language, and R for the depth-20 (or depth-12 for m=75..79 or depth-8 for m=80..81) descending exact ancestry overapproximation from [inverse-exact-range.js](inverse-exact-range.js). R contains every reachable boundary: initially all canonical outputs lie in E union O (including the root); each refinement preserves the root and every reachable successor. For a finite union D of target cells intersected with R, define P(D) as the exact previous-even overapproximation obtained by taking an inverse even-output return, then up to M inverse odd-output returns, where M is the maximum leading counter of any word in D. The bound M is valid by the leading-3 growth on odd returns and the following even return's leading-counter transfer, as derived in [InverseEven.md](InverseEven.md). Each inverse step is restricted to R. All authentic previous even boundaries of D lie in P(D). Thus if D,P(D),...,P^k(D) omit the root and P^k(D) is empty, D is unreachable at any even boundary.

The [driver](depth-three-infinite-ancestry.js) forms an exact automaton for each cell in the depth-three partition: a fixed number of 3 symbols for a singleton coordinate, and that prefix followed by an unrestricted 3 loop for a ray. It takes their union and then performs the exact previous-even operation. The [receipt](depth-three-infinite-ancestry-receipt.json) records:

| Outer m | Infinite cells | Successive maximum counters (empty = -1) |
|---|---:|---|
| 0..24 | 28 | 23, -1 |
| 25..49 | 31 | 48, 21, -1 |
| 50..74 | 40 | 74, 36, 3, 29, -1 |
| 75..79 | 8 | 79, 40, 14, 34, 9, 21, -1 |
| 80..81 | 3 | 81, 39, 14, 36, 11, -1 |

The root is absent at every stage. The third sequence shows that monotonic decrease of the leading counter is not assumed or necessary. A union of all 1,070 infinite cells at once hit the inverse preimage state limit; splitting by outer counter makes the exact approach feasible for the five ranges above. No claim is made for m>=82, the separate unbounded-outer regime, other variants, or arbitrary-depth dirty boundaries. The automata proof is paper-level with an executable finite certificate, not Lean accepted.
