# Global monotone span and finite-target exclusion

**Theorem.** For all nine literal alternating-gap machines, every successful canonical return S(G) has span

    P(S(G)) >= P(G),     P(G)=sum_(g in G)(g+1).

The following are certified lower bounds on the increase, conditional on the output parity.

| F0 | even | odd |
|---|---:|---:|
| 0RA | 5 | 3 |
| 1RA | 5 | 3 |
| 0RE | 5 | 3 |
| 1LB | 2 | 0 |
| 0RB | 4 | 2 |
| 1LA | 5 | 3 |
| 1LC | 5 | 3 |
| 0LC | 5 | 3 |
| 0LE | 5 | 3 |

This applies to arbitrary natural gap words, without stripping the leading 3 run and without clean, funding or reachability assumptions. P is the distance from the head to the farthest listed left one (zero for the empty list).

## Finite weighted graph proof

Use the exact scanner/reverse-decoder transitions of [OddRank.md](OddRank.md) and [OddRankExtended.md](OddRankExtended.md). For each parity, initialize the decoder appropriately (the even output starts with 20, of weight 4); on an input g emitting word w, weight the directed edge by P(w)-(g+1). Include an edge for every accepted terminal output, weighted by its output span. On a complete accepting path, the initial weight plus edge weights is exactly P(S(G))-P(G).

Enumerate g=0,...,14. All g>=14 take the same guard, with exactly one output gap equal to g plus a constant and all other output gaps unchanged. This follows directly by inspection of the scanner branches, including the 0LE normalization by -3 followed by at most -4, and the 1LB INC copy. Consequently the weighted edge and destination are independent of g for all g>=14. The code checks the adjacent boundary values 14 and 15 as an additional sanity check; the analytic branch argument covers the entire ray.

Remove states not coaccessible to the accepting terminal. Integer shortest-path potentials d are computed, and every remaining edge u->v of weight c is checked for d(v)<=d(u)+c. The initial potential is exactly 4 or 0 as appropriate. The terminal potentials give the table above by telescoping over arbitrary path lengths. This is a finite integer certificate, not a bounded-word enumeration. All successful paths are covered; halt queries are not claimed to be returns.

## Authentic root fence

For a fixed clean depth-three tuple (m,x,y,z), the span is 22+4(m+x+y+z). All 4,780 singleton halting cells of the [complete bounded-outer partition](DepthThreeFirstPhase.md) thus have a finite common maximum span per variant. Replay the exact canonical orbit from C(202), checking against these cells until the span first strictly exceeds their maximum. By the theorem, none can occur at any later return, regardless of how long the orbit survives.

| F0 | Excluded singleton cells | Maximum target span | Successful returns to fence | Span at fence |
|---|---:|---:|---:|---:|
| 0RA | 311 | 1390 | 447 | 1392 |
| 1RA | 312 | 1390 | 450 | 1393 |
| 0RE | 311 | 1390 | 446 | 1393 |
| 1LB | 311 | 1390 | 446 | 1393 |
| 0RB | 813 | 2334 | 762 | 2335 |
| 1LA | 857 | 2330 | 761 | 2332 |
| 1LC | 1049 | 1450 | 469 | 1451 |
| 0LC | 359 | 1390 | 447 | 1392 |
| 0LE | 457 | 1390 | 449 | 1391 |

Run `node span-fence.js` to reproduce [span-fence-certificate.json](span-fence-certificate.json), including the exact prefix move counts, fence endpoint words and graph potentials. The exact RLE return implementations are used for the finite prefixes, with integer arithmetic and explicit span checks.

This provides an all-time exclusion of the singleton cells; it is not a cutoff-based assertion about unbounded cylinders. It also provides a reusable way to discard any finite set of prepared targets as soon as the root exceeds their maximum span, avoiding expensive ancestry DFA calculations for bounded targets. No source-Lean acceptance or full-machine Cover is claimed.
