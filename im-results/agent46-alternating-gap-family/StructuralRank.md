# Run-length-independent structural potential for odd phases

**New theorem at the exact canonical-map interface (six standard variants).** Let s(G) count all gap symbols other than 3 in a natural word G. For any odd-only sequence of successful canonical returns G ->* H, regardless of the initial leading run and the sizes of any counters,

* s(H) <= 3 s(G)+1 for 0RA, 1RA, 0RE, 0RB, 1LB;
* s(H) <= 8 s(G)+1 for 1LA.

The same bounds hold at every intermediate odd endpoint. There are no assumptions about clean/funded counters, suffix length, gap magnitude or blank ancestry. This differs fundamentally from the earlier strictly decreasing linear odd rank, which scales with total gap mass: the new rank ignores arbitrary long 3-runs. It bounds the number of counters/non-3 symbols needed throughout an odd phase in terms of **initial skeleton complexity alone**. It is not a blank-root decision.

## Proof

Strip the leading run of 3 (exact leading transport), and clamp each remaining gap g to min(g,5). Pad twice on the left with 6, twice on the right with 7. Sum the integer weight of every consecutive trigram. The table for the first five variants has default weight 2 when the last symbol is in {0,1,2,4,5}, zero otherwise; add the listed nonnegative corrections in structural-rank.js. For 1LA use its separate table, default weight 3 for the same non-3 symbols. Denote the resulting rank Q. Each non-3 gap contributes at least the default scale c, so c*s(G)<=Q(G). The weight of 333 is zero. Long runs of 3 thus have no effect beyond their first two and last two local contexts.

Use the exact odd-branch transducer in odd-rank.js, with initial pending digit 1, and retain two previous input and output symbols, plus the input-start and output-start flags. Exclude first input 3 and remove leading output 3, justified by leading transport. The abstract input symbol 5 represents every actual gap >=5. Enumerate concrete representatives 5..9; all larger gaps have the same guards and clamped output as 9, since the maximum downward shift is four and all other emitted gaps are fixed. The 1LB INC transition shifts by +3, also stable in this abstraction. Every concrete odd return gives an accepting path in this finite product, even though the abstract graph can admit additional paths. Each edge carries the difference between the input and output rank contributions, with final padding on accepted end transitions. The sum along a path equals Q(G)-Q(H).

Keep all states coaccessible to the accepted end. Integer shortest-path potentials d are computed and independently checked on *every* retained edge (u,v,w), d(v)<=d(u)+w. The start potential is zero and the accepted end is nonnegative. Hence all accepting paths telescope to Q(G)>=Q(H). This also includes the infinite growth ray (no exception is needed for weak monotonicity).

For the upper envelope, form the finite automaton storing two previous abstract input symbols. Read normalized words with edge weight W(a,b,g)-A*[g!=3]. Check an integer longest-path potential on every edge and both end padding contributions. The verified envelopes are Q(G)<=6*s(G)+2 for the shared table and Q(G)<=24*s(G)+3 for 1LA. Combining with the lower bounds and nonincrease gives the stated result.

## Exact receipt

* 0RA: 274 coaccessible states, 2586 edges, minimum drop 0; envelope 6s+2, scale 2.
* 1RA: 275 coaccessible states, 2597 edges, minimum drop 0; envelope 6s+2, scale 2.
* 0RE: 288 coaccessible states, 2740 edges, minimum drop 0; envelope 6s+2, scale 2.
* 1LB: 343 coaccessible states, 3213 edges, minimum drop 0; envelope 6s+2, scale 2.
* 0RB: 317 coaccessible states, 3059 edges, minimum drop 0; envelope 6s+2, scale 2.
* 1LA: 336 coaccessible states, 3076 edges, minimum drop 0; envelope 24s+3, scale 3.

Run node structural-rank.js. Floating-point LP suggested the weight tables, but the committed certificate uses only exact safe integers and checks every edge and boundary; no solver or bounded input enumeration is involved in the proof. rankRLE evaluates the rank using BigInt arithmetic with constant work per compressed run.

## Why this matters

A normalized word with s non-3 gaps can be represented by its s-letter non-3 skeleton and at most s+1 unary 3-run counters (the initial leading run can be handled independently). A first odd phase from a fixed skeleton therefore never requires more than the displayed bounds on non-3 symbols, independent of the magnitudes of its counters. This is a finite-control, bounded-dimension counter interface for arbitrary underfunded and dirty words, unlike the previous clean-depth classifications. It does **not** by itself imply a semilinear first-event relation, a bounded number of even phases, or a root-specific invariant. The immediate next step is to characterize the affine counter updates on the bounded skeleton graph, especially equality-rank strongly connected components, so that symbolic first-event computation need not expand long counters. The three extended variants have separate scanner dynamics and are not covered here. No source-Lean proof or global Cover decrement is claimed.
