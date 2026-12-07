# Row 40: a 17-state right-stack invariant for an unbounded coupled return system

Exact frozen 1LA row 40: `1RB0LD1RC0LD0RD1RE1LB1LF1LA---1RF0RA`, unique hole E1. **New all-time paper proof**, 2026-12-07, Agent32. Original-source Lean accepted; exact literal receiving leaf Cover accepted; parent integration pending. No global decrement claimed.

## Configuration language and local kernels

At A write (L,R), with both words nearest first, L excluding the head, R including it; both are eventually zero and may be padded at the far end. Write P(n1,...,nk) = 01^n1 ... 01^nk 0^infty, all ni>0. Let a=01, b=001. The two section types are:

- X: L=P(nonempty list), R=w. In addition, if n1=1 then w begins 01.
- Y: L=P(any list), R=101w.

Both require the same right-word predicate Safe(w) defined below. The blank root reaches Y with list [1] and w=0^infty in 10 primitive transitions: A with five blank right bits returns at 7 to left prefix 111 and right prefix 11, then the three-step 11A1 return. No hole occurs in these transitions.

The following exact A-to-A kernels use physical left-to-right notation with A before the scanned symbol; unspecified tails are arbitrary:
```
0A01   -> 10A0    (5)
A0001  -> 1110A   (6)
A00000 -> 111A11  (7)
A0010  -> 11A11   (4)
11A1   -> 0A10    (3)
00A1   -> 1A11    (5)
01A1   -> 10A0    (4)
```
All seven are direct substitution of the displayed twelve-slot table, never querying E1. The two dangerous X prefixes 0011 and 00001 query E1 at times 3 and 6 respectively (number of moving steps before query). We exclude them rather than assign any E1 fill.

For a positive integer k or k=0, scan leading singleton blocks (01)^k in L during A1. After A1=0LD, each D0=1LB then B1=0LD consumes exactly one singleton and deposits 01 to the right of D's head. For the next block with length n>=3, n=2, or blank end, the remaining D/B/F/C/E steps give the following three *parameterized* A returns, with T,U arbitrary tails:
```
L=(01)^k 0111 T, R=1U -> L=0T,  R=101(01)^k 0U    (5+2k)
L=(01)^k 0110 T, R=1U -> L=01T, R=(01)^(k+1)0U    (6+2k)
L=00 T,          R=1U -> L=1T,  R=11U           (5)
L=(01)^k 00 T,   R=1U -> L=1T,  R=111(01)^(k-1)0U (5+2k), k>=1
```
The last two are used only at the all-zero end. These formulas follow by induction on the repeated D0/B1 pair; the final branches are D1/F1, D1/F0/F1, or D0/B0/C1/E0 respectively. In all cases E, if entered, scans zero.

## Section transitions

For X, Safe forces w to begin 0 and not 0011 or 00001, so exactly the following prefixes exhaust w:
- 01U: increments the first left run by 1; X with 0U.
- 0001U: prepends run 3; X with U.
- 00000U: the 7-step kernel followed by 11A1 gives Y with list [1] followed by the old list, and w'=U.
- 0010U: the 4-step kernel then 11A1 gives L=0P, R=101U. Since the old list's first run n is at least 2 (the singleton guard), the normalization 00A1 then 11A1 gives Y with first run n-1, and w'=01U. This normalization works for any n>=2.

For Y, remove k leading singleton blocks from the list.
- If next n>=4, the first parameterized return above leaves first run n-3, Y with w'=a^k b w.
- If next n=3, that return gives L=0P(remainder), R=101 a^k b w. For each further run m>=1, normalize 00A1 then 11A1, with exact cost 8, changing L=00 1^m T into L=0 1^(m-1)T, and prepending a to w. If m=1, continue through the remaining singleton runs; if m>=2, this is Y. If the remainder is empty, the 5-step 00A1 then 4-step 01A1 returns X with singleton left list and w'=aa a^j b w for some j>=0. Thus the resulting Y or X prepend is included in the families below.
- If next n=2, the second parameterized return gives X, w'=a^(k+1)b w. The surviving near run has length 1 when the remainder is empty; otherwise its single deposited one merges with the next positive run (of length m), producing a run of length m+1. The singleton guard holds in either case.
- If all runs are singleton, the final two kernels followed by 01A1 give X, first run 1, w'=011 a^(k-1)b w (k>=1), or w'=aa w (k=0).

Each new X satisfies its singleton guard. Each return is positive and all normalization loops terminate because each repetition removes one run from a finite list. In particular the *entire* two-stack execution is covered by the following right projection, not merely a finite prefix:
```
X 01U    -> X 0U
X 0001U  -> X U
X 00000U -> Y U
X 0010U  -> Y 01U
Y w      -> Y a^k b w
Y w      -> X a^(k+1)b w
Y w      -> X 011 a^k b w
Y w      -> X aa w       (all k>=0)
```
The X exit in the n=3 terminal case is a member of the second X family (its exponent is >=2).

## Finite inductive invariant

Read finite right words far-to-near, starting at state 0, prepending bit i by the transition d_i. Since d_0(0)=0 this is well-defined modulo trailing zeros. Safe states S={0,2,4,5,6,14,15}. The table is (state,d0,d1):
```
0  0  1
1  2  3
2  4  1
3  5  3
4  6  1
5  7  8
6  9  8
7 10 11
8 12 11
9  1 11
10 13 11
11 11 11
12 14  3
13  3 11
14 15  1
15 16  8
16  8 11
```
For a word v, D_v(s) means prepend v to a suffix with state s (compose from right to left). For **all 17 suffix states** direct finite checks give:
1. D_1(s), D_0011(s), D_00001(s) are outside S.
2. D_01(s) in S implies D_0(s) in S; D_0001(s) in S implies s in S; D_00000(s) in S implies s in S; D_0010(s) in S implies D_01(s) in S.
3. For s in S, D_b(s) is in M={2,4,14}, D_a(M)={2} subset M, D_011(M)={5} subset S, D_aa(S) subset S. Also M subset S. This proves all four unbounded prepend families by induction on k, not bounded enumeration.

Initial suffix state 0 is safe. Every finite positive return above preserves the full section invariant, so there exist arbitrarily long runs from the actual blank start using only defined transitions. Consequently every full machine compatible with the partial table is nonhalting, independent of the E1 completion. This proves the literal-level mathematical claim, including its original-source Lean transport, and its exact receiving leaf Cover, but not the parent Cut.

The automaton was discovered by predecessor saturation of the projected pushdown system and minimization of the resulting reverse-language automaton. The discovery algorithm need not be trusted: the explicit 17-state certificate and the local/inductive return rules above suffice. See companion checker OneREOneLAR40.js. The finite checker also verifies the stronger scan-state conditions M does not contain state(1U) or state(empty), and D_0(s) in M implies D_01(s) in S. The source proof Raw30OneREOneLAR40.lean uses these stronger conditions to keep four inductive phases X, Y, D-scan, and normalization instead of explicitly counting k; each phase step is positive and the D-scan phase consumes one run block at a time. Original-source workflow [47793232234](https://github.com/FlareZ123/bb6/actions/runs/47793232234) accepted at source 5f23b867cdf9d381c146677ad89cfe811620b009, artifact 16047722037, SHA256 8237807d7de97554ba80ee568ffb3b2d977b0c8279e8aa3fce4305b20813bef1. The first run failed only on synthesis of Decidable (Safe []), corrected by definitional equality; all exact transition lemmas and goodReturn passed before that repair. The final gate audited never with only propext, Classical.choice, Quot.sound. Local archive reset and subsequent reconstruction was incomplete; original-source CI is the authority.

Exact receiving adapter `BB6.Agent32Raw30OneREOneLALeaf.R40.cover : Cover (WeightedBound 24000000) table` passed group 0 of [47793877787](https://github.com/FlareZ123/bb6/actions/runs/47793877787), source 1a054f560f06703ee8be35964e91a2eaf2525452. Group artifact 16047774564 SHA256 30d51aa6d11d8ec9f22fd38b9548aebb8cdad096cecd0d1dc7c9d0d585ad23e1 contains all thirteen manual leaf adapters, verified by exact slot extensionality, not a row-name alias. Parent still has two manual residuals 39/60 and separate block/late joins.
