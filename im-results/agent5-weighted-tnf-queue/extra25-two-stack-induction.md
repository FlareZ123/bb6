# Two-stack induction for the two unresolved Raw11 Extra25 one-hole machines

**Status:** mathematical proof draft with independent primitive-step replay of its identities (2,564 tests); original-source Lean checking and parent Cover assembly pending. These are the two exact literals reported as unresolved by Extra25 job 141478454225 in run 46305075648. No new global Canonical37 decrement is claimed.

The two partial machines are

    1RB0LB_1RC1LB_0LA0RD_0LA0RE_1LC1RF_---1RD
    1RB0LB_1RC1LB_0LA0RD_0LA0RE_1LD1RF_---1RD

They differ only at E0. When E0 is reached from D1, its left neighbor has just been cleared by D1; E0 writes 1 and goes left to C or D, and C0/D0 both write 0 and go left to A. Hence the differing branches have identical three-step D1/E0/C0-or-D0 behavior. We prove that neither blank orbit ever queries F0, so both tables have a Cover at every weighted bound once transported to the source semantics.

## Section notation and exact elementary identities

Write D(L,n,B) for the head in state D on a right run of n ones, with tape

    ... 0 L 0 [D] 1^n 0 enc(B) ...

where L is a finite binary word written far-to-near; the 0 immediately left of the head is explicit. B is a finite list of bits followed by infinitely many zeros, with token encoding enc(0)=0, enc(1)=01, concatenated in order. The bracket precedes the scanned cell. Trailing blank zeros in either tail are immaterial. A leading zero of L may therefore be supplied from the blank tail. All displayed arrows are finite positive primitive runs, with no F0 query.

**Sweep/push:** for k >= 1 and s in {0,1},

    D(L,3k+s,B) -> D(L1,1,s::B)                        (k=1)
    D(L,3k+s,B) -> D(L0(011)^(k-2)1,3,s::B)             (k>=2)

Proof: D1 E1 F1 converts each 111 to 011, moves right by three and returns to D. After k such blocks, D0 (s=0) or D1 E0 C0/D0 (s=1) returns to A on the last 1 of the last 011 block. The right suffix is now 0 W, where W=enc(B) if s=0, and W=1 enc(B) if s=1. Write the last block and preceding word as X01[A1]0W. The eight instructions A1 B1 B0 C1 D0 A0 B0 C0 give X11[A1]0W (three consecutive ones at the old block). Next A1 erases the scanned 1, B1 sweeps the two preceding ones plus any contiguous ones at the end of X, B0 turns on the first zero to the left, and C1 erases the first one before D. When k=1, X=L0 ends in zero, so the preceding two ones yield the new D run 1, with left word L1. When k>=2, X=L0(011)^(k-1) ends in exactly two ones, so the preceding four ones yield new D run 3, with left word L0(011)^(k-2)1. In either case the erased A cell and next zero give right tail 00W = 0 enc(s::B). The costs are 17+2s for k=1, and 3k+16+2s for k>=2. All D sweeps have an explicit 111 block or a permitted residue 0/1; no F0 is used.

**Pop:** if L=P0 1^t and B=1^j 0 B', then

    D(P0 1^t,1,1^j 0 B') -> D(P1,t+2+2j,B').

Proof: D1 E0 C0/D0 followed by A0 B0 C1 changes D(L,1,B) to tape L11 0 [D] enc(B). Each leading token 01 uses D0 A0 B0 C1, adding two ones to the left word and returning to D on the next token. At the first zero token, the next cell is also zero (the start of the next token, including blank padding). D0 A0 B0 C0 returns to A on the last of two new ones, with t+3+2j contiguous ones immediately to its left. A1 B1^(t+3+2j) B0 C1 yields D with left word P1, run t+2+2j and tail 0 enc(B'). The run is positive; the cost is t+16+6j. The final state may have any positive run length, but none of the primitive transitions before that endpoint query F0. In particular the arbitrary input B is not assumed to satisfy an additional modular invariant.

## Mutually inductive return laws

For every P,t,B and k>=1, and every P,t,j,B' and k>=0, respectively, the following are safe finite positive runs:

    Even(k): D(P0 1^t,3k,B) -> D(P1,t+3k,B).
    Odd(k):  D(P0 1^t,3k+1,1^j 0 B') -> D(P1,t+3k+2+2j,B').

Odd(0) is Pop. For Even(1) and Odd(1), use Sweep/push k=1 then Pop. The appended 1 increases t to t+1. Even(1) pushes 0, which Pop removes with j=0. Odd(1) pushes 1, which increases the initial run of one tokens from j to j+1; Pop then removes that run and its terminating zero. The asserted formulas follow.

Now k>=2, and assume both return laws at all smaller indices. Start at D(L,3k+s,B), L=P0 1^t. Sweep/push yields

    D(L0(011)^(k-2)1,3,s::B).

For k=2 this is D(L01,3,s::B). For k>=3 the left word expands as L00 (11 0)^(k-3) 111, i.e. L0 followed by an extra zero, then k-3 runs of two ones separated by zero, then a top run of three ones. Apply Even(1) to that top run of three: it pops the preceding zero into 1, increases the next lower run by 1 and gives n=6. If a run of two remains below, its length is now three. Apply Even(2), then Even(3), etc. until all k-2 top runs have been processed; the bottom zero following L has turned to 1. The precise resulting section is

    D(L01,3(k-1),s::B).

For k=2 it is already the displayed section with zero intermediate applications. Every Even index used in this reduction is <= k-2. Apply Even(k-1) to the top run of length one: this gives D(L1,3(k-1)+1,s::B). Apply Odd(k-1), with the top run t+1 of L1. If s=0 the right stack starts with zero, so j_new=0, B_new=B, and the resulting n is (t+1)+3(k-1)+2=t+3k. If s=1 and B=1^j 0 B', j_new=j+1, and n is (t+1)+3(k-1)+2+2(j+1)=t+3k+2+2j. This proves both return laws by strong induction. All recursive indices are smaller than k; the sequence ends before executing the final D query. Thus the statements do not assume that their output n is safe.

## Authentic blank orbit

Primitive replay reaches D(1,1,0^infty) after exactly 16 steps in either table. This is a finite seed check; no prepared-state assumption. For P empty, t=1, and all-zero B (with j=0 and the same all-zero tail), the return laws specialize to

    D(1,3k,0^infty)   -> D(1,3k+1,0^infty)     (k>=1)
    D(1,3k+1,0^infty) -> D(1,3k+3,0^infty)     (k>=0).

The left word 1 is represented as 01 with an implicit blank zero, and P1=1. The orbit therefore passes through n=1,3,4,6,7,9,10,... with positive finite safe runs between successive sections. This establishes an unbounded nonhalting orbit for every completion, because every used transition is fixed and neither macro ever reads F0. The two literal machines share this proof.

## Evidence and next step

An independent set-based primitive simulator replayed both elementary sweep identities and both derived return laws on both exact machines: 2,564 parameter/tail cases, up to k=7 for elementary sweeps and k=5 for derived returns, maximum checked primitive segment length 1,931. These finite checks support the derivation but are not the universal argument. For example from the blank-tail section with t=1 the positive-run costs for n=1,3,4,6,7,9,10,12 are 17,35,43,101,109,273,281,723. The proof above relies on arbitrary-word identities and strong induction, not the finite tests.

Next: implement a source-level zipper version of Sweep/push and Pop, with canonical blank padding (or use the existing infinite-tape/packed correspondence); prove the mutually inductive laws and the blank seed, then generate the two literal Cover exports and register them for Extra25's exact retained parent tree. A full parent Cover must be checked independently, and only a source-connected consumer can change Raw11/global residuals.


## Exact primitive step clocks (additional analytic consequence)

Let (E_k(t)) denote the cost of the Even return and (A_k(t,j)) the cost of the Odd return, following the particular constructive proof above (not necessarily the first occurrence of its endpoint). Define integers (e_0=8, e_1=34), and for (k\ge1),

```
e_(k+1) = 3 e_k - e_(k-1) + 6.
```

The constructive return clocks are

```
E_k(t) = t + e_k                  (k >= 1)
A_k(t,j) = t + e_k + 8 + 6j        (k >= 0).
```

Proof: the Pop cost is t+16+6j, giving A_0. The k=1 push costs 17 or 19, then the respective Pop costs (t+1)+16 or (t+1)+16+6(j+1), giving E_1 and A_1. For k>=2 the construction has push cost 3k+16+2s, then returns E_i(3) for i=1,...,k-2, E_(k-1)(1), and finally A_(k-1)(t+1,0) for Even or A_(k-1)(t+1,j+1) for Odd. The latter costs differ by 6(j+1) and the initial pushes differ by 2. Thus A_k-E_k=8+6j. Substituting gives

```
e_k = 6k+20 + sum_(i=1)^(k-2) e_i + 2 e_(k-1),    k>=2.
```

Subtract successive equations to obtain e_(k+1)=3e_k-e_(k-1)+6 for k>=2; k=1 follows from e_2=100. This proves the clocks by the same strong induction as the tape laws.

Set f_k=e_k+6. Then f_0=14, f_1=40, f_(k+1)=3f_k-f_(k-1); for convenience let f_(-1)=2. The blank-to-family(k) primitive clock is exactly

```
T_k = f_(k+1) - f_(k-1) - 22 - 2k.
```

Indeed T_0=16 and T_(k+1)-T_k=A_k(1,0)+E_(k+1)(1)=f_k+f_(k+1)-2. The displayed expression satisfies that difference by the recurrence. Equivalently f_k=7 L_(2k)+19 F_(2k), with Lucas L_0=2,L_1=1 and Fibonacci F_0=0,F_1=1. Consequently T_k grows as Theta(((3+sqrt(5))/2)^k), whereas the number of nonblank cells at that section is 3k+2. The families therefore give exact exponentially separated returns with linear section support.

Independent primitive replay of both tables checked the first thirteen epochs (k=0..12) at times 16,68,212,594,1598,4230,11124,29176,76440,200182,524146,1372298,3592792. At the final epoch each machine has exactly 38 marked cells (37 in the D run and one two cells left of the head). This verifies the finite sample only; the clock formula itself follows from the constructive induction above. No extra cutoff or conjectural asymptotic is used.
