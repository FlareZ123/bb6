# H231: gap-stack obstruction before the first left adjacency

Machine: `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` (H231).
This is an intermediate research result, not a decision, Cover proof, or new upstream source acceptance.

Use the exact A/B boundary macros of [the upstream one-sided word-stack reduction](https://github.com/google-deepmind/cryptids/tree/ab67d842db2f8a93efec9419fcdcb9ed19f495df/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH), with A reading the first right cell and B reading the last left cell. The left finite word L is written far to near; the right finite word R is written near to far. Trim exterior zeros. Three blank-start primitive steps give B(empty,11). The right word is a unique concatenation of tokens X=01 and Y=1, with implicit blank after its end.

## Exact reduction on the no-adjacent-ones domain

If L contains no 11, encode it uniquely as 10^g1 ... 10^gn, interior gaps gi>=1, final gap gn>=0. A has positive final gap (or empty L). Let U,V stand for arbitrary preserved contexts; write $ for the right end, l for the left end. These unit rules are obtained by substituting the gap representation in the upstream A/B macros; unit AX and B1-gap sweeps replace the grouped sweep by one positive-progress pair.

| Source | Destination |
|---|---|
| A X | 1 A |
| A $ | B YY$ |
| a A YX | (a+1) B X |
| a A Y$ | (a+1) B$ |
| a A YYY | (a+1) B X |
| l A YX, l A Y$, l A YYY | l B X, l B$, l B X, respectively |
| a A YYX | (a+1)1 A Y |
| a A YY$ | (a+1)1 A$ |
| l A YYX, l A YY$ | l 1 A Y, l 1 A$, respectively |
| l 0 B | l A |
| a 0 B | (a+1) A |
| 1 B | B YY |
| l 2 B | l B XX |
| a 2 B | (a-1) B XX |
| l 3 B | l 1 A Y |
| a 3 B | (a+1)1 A Y |
| 4 B | EXIT (first birth of adjacent ones) |
| g B, g>=5 | (g-4)1 A X |
| l B | l 1 A X |

Here a>=1; all unspecified contexts are unchanged. EXIT is **not** a halting instruction. The B0000 macro replaces the final four zeroes by 10. For final gap exactly 4 the preceding one becomes adjacent to the inserted one; for gap >=5 the residual gap remains positive. All other rules preserve the no-11 domain, including B2 decrement, which may introduce a zero only at the new head gap. The undefined F1 query in the upstream boundary system occurs for B with left suffix 1100, impossible in this domain. Therefore an infinite gap-token computation from l B YY$ avoiding EXIT suffices to prove original-machine nonhalting. Any halting blank trajectory must first hit a B boundary with final gap exactly 4 in this reduced computation. No bounded gap hypothesis is required.

This gives a narrower target than the original B1100 gate and avoids tracking arbitrary binary left words until the first adjacency. It does not assert that EXIT is reachable or impossible.

## Negative discovery results

A 500,000 grouped-boundary diagnostic did not encounter adjacent ones, but did encounter left gap 4 in A mode; bounding all left gaps by 3 is false. A sound high-gap abstraction (classes 0,1,2,3,4,>=5) with exact right pushdown and left suffix memory did not close the EXIT question. Restricting the left suffix transitions by forward reachable-edge saturation did not suffice for tested lengths 1 through 5. These are inconclusive abstractions, not concrete counterexamples. Avoid repeating raw scans or claiming that a finite safe prefix proves the guard.

Next target: retain correlations of buried gaps with the right stack across complete excursions, or construct a genuine inductive certificate for EXIT exclusion. The exact upstream macro proofs and the bb6 Raw10 integration interfaces remain the intended source bridge.
