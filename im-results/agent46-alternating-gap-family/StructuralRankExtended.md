# Run-length-independent structural bounds for the three extended gap variants

**Theorem (exact canonical-map interface).** Write s(G) for the number of gap symbols in G unequal to 3. Every finite odd-only successful return sequence G ->* H for the three extended literal machines satisfies

* 0LC: s(H) <= 6 s(G)+1;
* 0LE, 1LC: s(H) <= 5 s(G)+1.

This holds at every intermediate odd endpoint, without clean/funded, gap-magnitude or length restrictions. Together with [StructuralRank.md](StructuralRank.md), all nine literal variants now have run-length-independent structural bounds for odd phases. These are paper-level theorems with exhaustive integer graph certificates, not Lean source acceptance or an authentic blank-root decision.

## Proof

Use the exact streamed scanner and reverse decoder in [OddRankExtended.md](OddRankExtended.md), including both synthetic-pair possibilities for double gaps. Its source is [odd-rank-extended.js](odd-rank-extended.js) (blob 0e2c65108ed362e38bfceec0d32c7f3a654c6edb). Strip the leading run of 3 (exact leading transport), clamp gaps to min(g,5), and pad with three 6s and three 7s. Let Q be the sum of the four-gram weights in the embedded tables of [structural-rank-extended.js](structural-rank-extended.js). Each weight is the scale c times the indicator that the last symbol is an ordinary non-3 gap, plus a nonnegative integer correction. In particular Q(G)>=c*s(G), and the all-3 weight is zero.

The graph state is the exact streamed odd scanner state, three preceding clamped input and output symbols, and flags for initial input and output. Leading input 3 is excluded, and leading output 3 stripped. Each edge has weight equal to input minus output rank contribution; successful EOF edges include all end padding. Every actual successful odd return induces an accepting path. Gaps >=12 may be represented by 12, by the high-gap lemma in OddRankExtended.md: a high input appears exactly once in the output with at most seven subtracted, so all clamped symbols and all stripping decisions are unchanged. This covers arbitrary natural gaps without a numeric cutoff. Unlike the strict odd rank, the growth ray is included.

Compute integer shortest-path potentials d on the coaccessible graph. The checker verifies d(0)=0, d(accept)>=0 and d(v)<=d(u)+w(u,v) for every edge, so telescoping gives Q(H)<=Q(G) for each odd return. Iteration proves monotonicity over any finite odd phase.

An independent upper-envelope graph retains three prior clamped input symbols, reads normalized gap words, and charges W-A*[g!=3]. Its integer longest-path potentials satisfy the opposite edge inequality, with initial zero and final padded charge bounded by B. Hence Q(G)<=A*s(G)+B. Combining c*s(H)<=Q(H)<=Q(G) proves s(H)<=floor((A*s(G)+B)/c). The weights and all constants are fixed integer data; the verification does not call an LP solver.

## Exact receipts

| Variant | Coaccessible states | Odd edges | Min drop | c | A | B | Structural bound |
|---|---:|---:|---:|---:|---:|---:|---|
| 0LC | 2021 | 26028 | 0 | 160 | 960 | 160 | 6s+1 |
| 0LE | 2862 | 34651 | 0 | 198 | 990 | 394 | 5s+1 |
| 1LC | 3486 | 39490 | 0 | 100 | 500 | 109 | 5s+1 |

Each envelope graph has 252 reachable states and 1511 edges. The three odd graphs contain 100169 retained edges, and the envelopes another 4533. A Python port of the scanner and SciPy LP suggested weights; exact rational scaling worked for 0LC and 0LE, while 1LC required a mixed-integer feasibility solve near a numerical LP solution. All integer inequalities passed in Python, and the actual repository JavaScript scanner independently produced the same retained edge counts and envelope constants with exact integer checks. The JavaScript run used an in-isolate DEFLATE decoder with Adler verification rather than Node's native decompressor; the committed verifier uses Node's built-in zlib. Raw reachable-state totals (before coaccessibility filtering) are 2086, 2963, and 3486, respectively.

Reproduce with `node im-results/agent46-alternating-gap-family/structural-rank-extended.js`. The table encoding is a fixed 8192-byte little-endian uint16 array of 4096 nonnegative corrections indexed by the base-8 four-symbol word, zlib-compressed for storage. The exported rankRLE evaluates using BigInt, independent of the length of a unary run.

## Research implication and limit

For fixed initial skeleton, every odd phase has bounded counter dimension, including the LC/defect branches previously lacking this guarantee. It permits an all-natural counter investigation of the equality-rank strongly connected components without expanding astronomical unary runs. It is not a bound on the number of even phases, a semilinearity theorem, a source-checked Cover, or an exact BB(6) result. The authentic ancestry of fatal cylinders is still open; the next useful step is to exploit exact finite-control SCCs and counter guards, not rerun raw blank trajectories.
