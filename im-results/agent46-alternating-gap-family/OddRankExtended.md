# Odd-phase rank for the three LC/defect variants

Together with [OddRank.md](OddRank.md), this proves a **finite ranking bound for every odd phase of every one of the nine literal alternating-gap machines**, for arbitrary prepared canonical natural gap words. An infinite odd-only trajectory eventually enters exactly the leading-3 growth ray N(G)=20. This does not yet resolve the authentic blank orbit or its even-return recurrence.

For 1LC,0LC,0LE use the shared integer trigram weight table W in [odd-rank-extended.js](odd-rank-extended.js). Write N(G) for G stripped of its leading 3-run, map each gap g to min(g,5), pad twice with start symbol 6 and twice with end symbol 7. Let T be the sum of W over consecutive trigrams, with omitted entries zero. The rank is

    R(G) = T + 866 * sum_{g in N(G)} max(g-5,0).

All W entries are nonnegative and at most 2376. Every successful odd return for N(G) != 20 decreases R by at least 172. As in OddRank.md, the exception is an exact infinite-growth ray 3^n20 -> 3^(n+1)20. Thus before an even return, F1 query, or entry to the ray, there are at most floor(R(G)/172) rank-decreasing returns. In particular R(G) <= 2376*(|G|+2)+866*sum(G), a linear bound in total gap mass and word length.

## Derivation of the streamed scanner

The implementation follows [section-1LC.md](section-1LC.md) and [section-defect.md](section-defect.md). A far-to-near token (r,d) gives run length r and separation d from its farther neighbor. The fixed far run is (1,0); the current first run is 2 with separation D during the left scan. The common paths consume one gap per transducer edge: ordinary 3 appends (1,D),(1,1); gap2 appends (1,D), streams one (1,1) per subsequent gap1, then appends either (2,1) on 0 or two (1,1) on the other branch. All the ordinary exits and suffix decrements are those of the established common scan. The 1LC/0LC F scan starts by appending (1,D),(1,1), and appends x for every consumed F gap2, where x=(2,1) for 1LC and x=(1,2) for 0LC. For an exit at t>=4 it appends one more x. For t3 (B scan), the final base x must be held until either a B loop or B exit is seen. If there are j loops and a B0 exit, append x followed by j+1 ordinary ones; for B1 exit with j>=1 append x, j-1 ordinary ones and (2,1); with j=0 append the merged y=(3,1) or (2,2), respectively. The states B0, B+, B00, B+0 implement exactly these alternatives, emitting base x at the first loop and a one at each later loop. The t1 branch of 1LC either appends one ordinary run and exits/continues immediately, or performs the forced loop followed by a B scan with one completed loop; the E+ states implement that scan. The t1 exit of 0LC has no extra token.

The 0LE branch t2 appends (1,D),(1,1), continues with D=2. At t>=3, including absent, it absorbs the early A0->A1 path by appending (1,D),(2,1), then directly processes the decremented gap t-3 (or EOF) in the ordinary scan with D=1. This recursion is at most one call deep for the current input symbol: the ordinary scan either exits or enters a new state that consumes the next gap. At t1 it appends (1,D),(1,1) and starts the B scan. The L0,L1,L2 states distinguish zero, one, or at least two B loops and defer the first two loops' emission, precisely to handle the B1 merged run. For B0 append (1,2) and j ordinary ones; for B1 append (1,1) if j=0, (2,2) if j=1, or (1,2) followed by j-2 ordinary ones and (2,1) otherwise. Finish/continue branches use the exact B exit updates. All three scanners thus retain a finite control, and every emitted token and suffix modification follows the previously proved local laws.

## Reverse decoder with double gaps

Let F(a,D,b) denote the reverse gap pushes for one rightward pair:

* D=1,b=1: [a+1].
* D=1,b>=2: [2,0^(b-2),a-1].
* D=2,a>=2: [2,0^b,a-2].

When the rightward sweep consumes b with farther separation e=1, it takes the next original run r as its new first run a=r+1. If e=2, it instead inserts synthetic a=1,D=1 before the next original run; if e=0 it finishes. Hence the far-to-near transducer may store a pending second run b, or a zero pending marker indicating that a first run was just consumed. In the zero state, the next nearer token must have d=1 and becomes pending b. In the nonzero state, a nearer token (r,d) can be the original first run: emit F(r+1,d,b) and clear pending. If d=2 there is also the synthetic possibility: emit F(1,1,b) and set pending=r. The latter corresponds exactly to the preceding nearer pair having e=2. Starting with pending b=1 gives the odd branch (the far original run1 is consumed as second run). Starting empty and emitting 20 gives the even branch (far run1 is final first run a=2). At scan exit the actual a,D are known; a valid reverse branch must have a pending b and emit F(a,D,b), with D=2,a=1 forbidden. This exhausts the decoder: reversing any valid path yields the deterministic near-to-far pair sweep, and every such sweep determines a valid reverse path. The parser for 1LC has no double separators, so its nondeterministic option is never used. Both branches were compared with the established independent run-compressed section implementations in 30000 generated canonical configurations, including long F and B runs, large gaps, and halt queries; every accepted output and parity matched. The proof is the local-rule correspondence, not the sample.

## Integer graph certificate

Clamp input gaps >=12 to 12. All such gaps are preserved exactly once, with a possible fixed shift at most 7 downward (the 0LE normalization -3 followed by ordinary -4). They therefore remain >=5. Every newly created gap is at most 5. The abstract input/output trigrams and leading-3 stripping are unchanged by this clamping. Changing a clamped input by delta changes each rank by exactly 866*delta, leaving the difference unchanged.

The product graph retains the scan/reverse-decoder state, two prior abstract input/output symbols, the leading-output stripping flag, and the matcher excluding precisely normalized 20. It accepts all and only successful odd outputs except that exception. Edge weights are the input minus output rank contributions, with two end markers on each accepted path. Keep coaccessible states and compute shortest-path integer potentials as in OddRank.md. The exact checks (all edges and terminal difference) yield:

| Variant | States | Edges | Minimum rank drop |
|---|---:|---:|---:|
| 1LC | 719 | 7420 | 172 |
| 0LC | 379 | 4605 | 172 |
| 0LE | 554 | 6306 | 172 |

Run `node odd-rank-extended.js`. All arithmetic in the certificate is exact on its finite small integers, and the inequalities telescope on paths of arbitrary length. W was suggested by LP, but no LP solver is required to verify it. This extends the canonical-map classification to every literal in the family. It is not yet a Lean source proof, an even-return invariant, or a maximality Cover.