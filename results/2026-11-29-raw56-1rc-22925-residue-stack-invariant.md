# Universal nonhalting of Raw56/0LE/1RC leaf 22925

The partial two-symbol, six-state table

`1RB0RF_1RC0RB_0RD1RA_1LD1LE_1RC0LE_---0RD`

is nonhalting for every completion of F0. This resolves the final identified difficult leaf in the E1=0LE, E0=1RC branch by an unbounded inductive grammar rather than finite simulation.

## Invariant

At a C section, write the tape strictly left of the head (nearest first) as a positive one-run of length a followed by a list L of (zero-gap, one-run) pairs. Write the scanned cell and tape to its right as a list R of the same pairs, allowing the initial zero-gap to be zero. An empty list denotes the blank tail. The active section is (a,L,R).

The inactive left grammar LGood requires every pair (g,c) to have g≥1 and c≥2. For g=1, c mod 3 is 0 or 2. Otherwise c=3 and the next gap is 1. The inactive right grammar RGood requires g≥1, n≥3 and n mod 3 in {0,1}. When n mod 3=1, g≤3; if the preceding run has residue zero, additionally g≥2.

For backward motion the active a has residue 0 or 1; a singleton requires the next left run to be the three-one marker followed by a gap of one (or a blank tail). The active right head (b,n) satisfies n≥1 and n mod 3 in {0,1}; n=1 implies b=0. The more precise phase restrictions are:

| Active gap | Active run | Left-phase condition |
|---|---|---|
| 0 | residue 0 | a=1, or a=2 with next left gap≥3, or a=4/5 with next left gap 1 |
| 0 | n=1 | a=1, next left gap 1 |
| 0 | residue 1, n>1 | a mod 3 in {1,2} |
| 1 | residue 0 | a=1 with next left gap≥3, or a=4 with next left gap 1 |
| 1 | residue 1 | a mod 3 in {0,1} |
| ≥2 | residue 0 | backward condition above |
| ≥2 | residue 1 | b=2, a=1, next left gap≥2; or b=4/5, a≥3, a mod 3 in {0,1} |

An empty left stack satisfies every lower bound on the next gap, but not the equality to 1. For R empty, use the backward condition or the special entry a=2,L=[].

## Exact dynamics

Define return(L) by (1,[]) on an empty stack; on (g,c)::T it is (c+1,T) if g=1, otherwise (1,(g-1,c)::T). Let dec(d,R) subtract d from the first gap if present, and let insert(b,n,R) prepend (b,n), merging with the first run if its gap is zero. The primitive dynamics from C back to C have these complete cases on the invariant:

* R empty or initial gap b≥2: return on L, insert(a−1,3,dec(2,R)); cost a+4.
* Initial gap b=1: increment a and decrement b to zero; cost 3.
* b=0,n=1: remove the first pair. If the remaining R is empty, increment a by 3 (cost 3). If its first pair is (g,m) with g≥2, increment a by 3 and subtract 2 from g (cost 3). If g=1, replace a by 1, push (m,a+2) onto L, remove (g,m), and subtract 1 from the following gap (cost m+3).
* b=0,n=3: return on L, insert(a,4,dec(1,tail R)); cost a+8.
* b=0,n≥4: replace a by 1, push (1,a+1) onto L, subtract 3 from n; cost 5.

These operations preserve the full phase-sensitive grammar. In particular the dangerous length-two run is excluded, and none of the primitive paths queries the unspecified F0 transition. This is a proof over arbitrary finite stack lengths and natural-number run lengths.

## Kernel proof and reproducibility

The authentic blank start reaches C with (2,[],[]) after two primitive steps. The Lean theorem `BB6.Agent4Raw56.LE22925.next_good` establishes inductive closure; `next_run` supplies a strictly positive exact primitive execution of every macro, by induction on sweep length with arbitrary untouched tails. Iterating these two lemmas gives arbitrarily long defined runs from blank. The repository's original-semantics `live_never` bridge yields `BB6.Agent4Raw56.LE22925.never (m : Machine) (hm : compatible table m) : NeverHalts m`.

Both modules were compiled locally by Lean 4.36.0-rc2 against the accepted original-source dependency closure of run [46272165643](https://github.com/FlareZ123/bb6/actions/runs/46272165643), artifact 15314498291. Exported theorems use only propext, Classical.choice, Quot.sound. No admitted goals or native oracle.

Sources: [im-results/agent4-raw56-22925](../im-results/agent4-raw56-22925/). Run `python unpack_22925.py <destination>` to reconstruct the two exact source files, compile Raw56LE22925Grammar.lean followed by Raw56LE22925.lean with the accepted dependency closure on LEAN_PATH. The source SHA256s are e3fbdc78884e561aa9a19b7df7960a5e3a9ec4ba368351a27d0685bdf5219262 and 9ddab92c961b264ba6661ba45d06e14b27f8cfdb9bc15d2999e4953ad80198be respectively. Source commits 8d852eccd37ba3d0b2feb625a2b4a2bf00e2ca9c and 26cf777593084f1bf0302ef0809710cbc3fab3b8.

This is a universal individual-leaf result. Complete 1RC and 0LE parent Covers still require their exact source-checked consumers; no global canonical-roster decrement follows from this leaf alone.
