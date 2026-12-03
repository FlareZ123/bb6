# All-time exclusion of the common (12,2) halting cylinder at even boundaries

**Theorem.** None of the nine authentic blank-start alternating-gap machines ever has an even canonical return word in

    B = 20 3^12 4 3^2 4 W,

for any finite natural gap suffix W. This includes the initial canonical word C(202). The prepared cylinder B really is halting in all nine, as proved in [BorrowedCounters.md](BorrowedCounters.md); this theorem excludes it from **every authentic even boundary**, not merely from a finite root replay. It does not exclude its arbitrary-depth lifted versions, other F1 cylinders, or encounters at odd boundaries.

## Why the first even counter bounds its previous phase

Write an odd return as S(3^n U)=3^(n+h) V, where U,V do not start with 3. Every successful odd return has h>=1. To see this in the six standard decoders, the far fixed right run is 1. In the odd branch it is paired with the first newly appended run, which is always 1; the first emitted gap is therefore 3. If there are no appended runs, an odd exit has actual first run a=2, again emitting 3. This also applies to the three extended variants: the first appended token is always (1,1) (the original first separation is 1). The reverse decoder has no synthetic choice at that token, and emits 3. The only no-token ordinary exit is a=2,D=1. The leading-3 transport identity is exact in all nine, so the existing leading run is preserved. For an even return, the same transport identity inserts the old leading run immediately after initial 20. Thus if an even word has first counter m, its preceding odd phase contained at most m successful odd returns. The root C(202) and every even word begin 20 and have zero initial leading-3 length.

This bound gives a finite exact last-even inverse at every target language whose first counter is bounded, irrespective of how large or irregular its suffixes are.

## Safe finite abstraction for arbitrary natural gap values

Use alphabet 0,1,2,3,4,H, where H represents every natural gap >=5. The transducer from [OddRank.md](OddRank.md) or [OddRankExtended.md](OddRankExtended.md) has two branches, one for each parity. For each abstract input symbol H, take the union of the output/state alternatives for concrete inputs 5..13, clamping every output gap >=5 back to H. This represents every concrete possibility: all guards beyond 13 are identical, every gap >=13 passes through exactly once with at most a 7-unit decrease (0LE's -3 followed by ordinary -4), and all other emitted gaps are bounded. For H, the abstraction is deliberately nondeterministic; successive H choices may be inconsistent with a particular concrete gap's history. Hence abstract preimages can overapproximate actual preimages, never underapproximate them. No alphabet-closure assumption is needed.

For a regular target language D and a chosen parity, construct its preimage by the product of the transducer and D, updating the D state by each emitted word, then determinizing the finite nondeterminism (including the reverse decoder's choices) and minimizing. End-of-input emissions and rejected parity/halts are handled explicitly. Every concrete successful return of the chosen parity maps its abstract input into this preimage whenever its abstract output lies in D.

## Previous-even operator and induction

Let E be the language of words starting 20 and O be words starting 3. Suppose D is contained in E and has first-counter upper bound M (computed exactly on its DFA). Set P_0=Pre_even(D). For j=0..M include P_j intersect E in U; then set P_(j+1)=Pre_odd(P_j intersect O). This U overapproximates every possible immediately preceding even word of a trajectory ending in D: if the phase had j odd returns, j<=M by the preceding lemma, all intermediate outputs belong to O, and the previous even belongs to E. In particular this is a finite regular-language computation despite arbitrary suffix lengths, and may stop early when the intermediate O language is empty.

Starting D_0=B, compute D_(i+1)=U(D_i). The [executable](inverse-even.js) obtains the following state counts and exact first-counter bounds. Each of D_0,D_1,D_2 excludes root 202, and D_3 is empty:

| Variant | states D0 | states D1 | states D2 | states D3 | max first counter D0,D1,D2 |
|---|---:|---:|---:|---:|---|
| 0RA | 20 | 3049 | 169 | 1 | 12, 4, 0 |
| 1RA | 20 | 3145 | 177 | 1 | 12, 4, 0 |
| 0RE | 20 | 4141 | 196 | 1 | 12, 4, 0 |
| 1LB | 20 | 7646 | 229 | 1 | 12, 4, 0 |
| 0RB | 20 | 6617 | 172 | 1 | 12, 4, 0 |
| 1LA | 20 | 12848 | 205 | 1 | 12, 4, 0 |
| 1LC | 20 | 13642 | 476 | 1 | 12, 4, 0 |
| 0LC | 20 | 16554 | 323 | 1 | 12, 4, 0 |
| 0LE | 20 | 33578 | 591 | 1 | 12, 4, 0 |

If the authentic trajectory ever entered B at even index i, then for i>=3 its third previous even word would be in D_3, impossible. If i<3 the root would be in D_i, also impossible. Therefore B is unreachable at all even indices. This is a true all-time root exclusion of an explicitly halting prepared cylinder, not a sampled trace and not a statement that all possible halts are excluded.

Run `node inverse-even.js` for the all-nine certificate, or `node inverse-even.js 0RE 12 2` for a single variant. All states, paths and set operations are finite; the checker returns failure rather than a theorem if the first counter is unbounded, the root lies in an overapproximation, or the state/depth budget is exceeded. The proof is at the established literal canonical-map interface, not Lean source accepted. A next target is the bounded outer-counter rows of [ThreeCounterClassification.md](ThreeCounterClassification.md) and their deeper lifts; the unbounded first-counter case requires a different inverse abstraction or recurrence.