# Arbitrary-depth mixed dirty-stack first phases

**Theorem (exact canonical model, paper-level with finite terminal certificates).** All nine alternating-gap machines admit an exact counted first-event algorithm on words

    20 3^m T1 3^x1 T2 3^x2 ... Tk 3^xk 2,    k>=2,

where each Ti independently belongs to {4,20,202,201,200,21}. The outer counter m is arbitrary, and the inner counters need only meet the recursive signed budgets below. Thus an unbounded mixture of dirty phases is allowed, not merely a clean stack or the two particular dirty types in [PostClean.md](PostClean.md). Every first phase is finite. Seven non-LC variants always reach even, and the two LC variants have the exact exceptional conditions in section 4. The algorithm gives the endpoint or F1 query, number of successful canonical returns, primitive cost and gate counts. The [peak-credit extension](GeneralCreditLift.md) composes this collision through arbitrary enclosing wrappers funded against its actual maximum deficit, including exact halt transport. No authentic-root decision or new source-Lean acceptance is claimed.

## 1. Six phases of a common funded wrapper

For a normalized child U (no leading 3), suppose its first event is even after r odd returns, with normalized initial leading length zero, leading length ell_j after j odd returns, and next output 20 Q. Define

    D(j)=3j+1-ell_j,     D=D(r).

Assume all odd leading increments are 1 or 2, hence D(j) is strictly increasing. This holds for the base U=2, with r=ell_0=0, D=1, odd cost C=0, final cost e=37 and Q=32. The signed lift of [BorrowedCounters.md](BorrowedCounters.md) says that A(M,U)=20 3^M U is funded when M>=D. Its odd length and leading run at the last odd endpoint are r0=5r+3 and ell0=6r+3. If C,e are the child's accumulated odd and final costs, then

    C0=C+r(10M+434)+135r(r-1)+135,
    e0=e+30r+10M+36,
    Q0=3^ell0 4 shift_(M-3r-1)(Q).

Here shift is the signed leading-3 operation, allowed because the child's final leading run in Q is at least ell_r. The six tags are precisely the following changes to this virtual A:

| Tag T | Virtual M | Initial phase | r_T | ell_T | Required x |
| --- | --- | --- | --- | --- | --- |
| 4 | x | one prior odd step, +1 lead | 5r+4 | 6r+4 | x>=D |
| 20 | x | A at time 0 | 5r+3 | 6r+3 | x>=D |
| 202 | x+1 | after 1 countdown, strip 1 lead | 5r+2 | 6r+2 | x>=D-1 |
| 201 | x+1 | after 2 countdowns, strip 2 lead | 5r+1 | 6r+1 | x>=D-1 |
| 200 | x+1 | after 3 countdowns, strip 3 lead | 5r | 6r | x>=D-1 |
| 21 | x-1 | one prior odd step, +2 lead | 5r+4 | 6r+5 | x>=D+1 |

The prestep costs are 21 for tag 4 and 35 for tag 21, by the common prefix rules; the latter guard entails x>=2. For a countdown offset d the costs are C_T=C0-35d-5d(d-1)-10d r_T, e_T=e0-10d. For a prestep of cost c and lead H, C_T=c+C0+10H r0, e_T=e0+10H. In all cases replace ell0 by ell_T in the first run of Q0. The output is clean, with exactly one additional 4. At each internal odd step the leading increment is 1 or 2, including the prestep and the countdown offsets. Thus the hypothesis propagates from the base to arbitrary finite depth; the inner budgets are computed bottom-up by D_T=3r_T+1-ell_T. They depend on tags, not slack.

Let offset(T)=0 for 4,20; -1 for 202,201,200; +1 for 21. Define the nonnegative slack s=x-D-offset(T). It is important to allow x=0 on the three countdown tags when D=1. The proof never assumes a positive terminal slack or bounds any counter.

## 2. Exact partial clock and preserved slack

For virtual A(M,U) at odd time t=5a+d, 0<=d<=4, let U_j=3^ell_j W_j. Its leading run is 6a+d. For d<=3 the normalized remainder is

    T_d 3^(M-3a+ell_a-[d>0]) W_a,
    (T_0,T_1,T_2,T_3)=(20,202,201,200),

and the cost is

    C_U(a)+a(10M+254)+135a(a-1)+d(60a+35)+5d(d-1).

For d=4 it is 21 3^(M-3a-2+ell_(a+1)) W_(a+1), with cost

    C_U(a+1)+a(10M+254)+135a(a-1)+210a+10M+179.

These identities are the five-return lift and the first four prefix steps of [nested-odd.md](nested-odd.md), with signed shifts. For a prestep add its lead and cost, plus 10H per subsequent return; for a countdown offset use virtual time t=j+d0, subtract the initial countdown cost and 10d0*j. This proves random access at every odd time j, with recursion strictly descending in depth.

For W_j, the remaining signed budget is D_left=3(r-j)+1-(ell_r-ell_j). In every displayed partial state the current run equals D_left+offset(current tag)+s. Thus stripping the leading run and taking any odd suffix of the clock gives another funded mixed stack of the same depth and **identical slack vector**, even when a phase began with zero odd duration. Each wrapper finishes with normalized tag 200, and the last min(3,r_T) odd increments are 1. Consequently a nonempty mixed stack at zero remaining odd returns has tail (200 3*)+ 2, and at one or two remaining odd returns its tail is respectively 201 3^s (200 3*)* 2 or 202 3^s (200 3*)* 2. In these displays the runs are the original slacks. Its residual deficit is 1,3,5 at remaining r=0,1,2, and >=7 at r>=3. These are precisely the terminal hypotheses used in the existing terminal automata; no clean-initial-tag hypothesis is needed.

## 3. Arbitrary outer counter: a universal collision table

Let V be the entire inner funded mixed stack. If m>=D(V), the full A(m,V) clock applies. Otherwise choose the largest j with D_V(j)<=m+1, taking j=0 when m=0. Monotonicity and the signed lifting hypothesis give exactly 5j outer odd returns and endpoint

    3^(6j) 20 3^L T 3^X W,
    L=m+1-D_V(j).

Here L is 0 or 1, T is the phase tag of V_j, and W is the stripped current child. Its remaining clock r,D and the current first slack s satisfy X=D+offset(T)+s. If T=21 then L=0: the next inner odd step increases the lead by 2, so the next deficit increments by just one. If T=200 and L=1 then r>=1: at r=0 this would be the final odd endpoint and m would meet the full budget. Both statements follow from maximality, including the j=0 case.

The local collision rows are exactly those in [OuterCollision.md](OuterCollision.md), now indexed by phase rather than the original clean outer residue:

| T | L=0 | L=1 |
| --- | --- | --- |
| 4 | m0 row | m1 row |
| 20 | b2 | b3 |
| 202 | b4 | b5 |
| 201 | b6 | b7 |
| 200 | b8 | b0 |
| 21 | b1 | impossible |

For T=4 the local reductions require only X>=1, which holds since X>=D; the 200 continuation has M=X+1>=D or the leading transport is funded. All other rows have the exact X=D+s, D+s-1 or D+s+1 guard from the old proof. The non-gate shortage-one and zero-slack r=0 exceptions give the same six terminal languages; the residual W contains at least one wrapper because k>=2. For b0 the double-200 transfer advances one odd child return and the direct gate sees Y=D_new+s+1. For b1 the enclosed gate sees Y=D+s+1. For b5 the direct gate sees Y=D+s-1. Thus the full local normalization/shortage arguments of [TerminalSafety.md](TerminalSafety.md) and [FundedFirstPhase.md](FundedFirstPhase.md) apply with arbitrary starting tags. A shortage of at most four units is resolved by a maximal signed lift and reaches a residual with at most two child odd returns still pending; the final three countdown increments and preserved slack give exactly the prior terminal templates. The terminal automata classify those templates, not their ancestral clean parameterization.

## 4. Exact exceptional conditions for LC variants

For a short outer budget, use the row and r,s from section 3 (r is the child remaining count *before* any b0 double transfer). Let s2 be the first slack of W; W has k-1 wrappers, and its slack vector is preserved under its odd clock.

* All seven non-LC variants reach even, by the same exhaustive terminal-language proof. Every F0 encountered has gap 2 or 3; the 1LA gap-2 condition is unchanged.
* **0LC halts iff** row b0 has r=1,s=0, or row b5 has r=0 and s in {0,2}, or row b5 has r=1,s=0.
* **1LC halts iff** row b5 has s=0 and either r=0, or (k>=3 and s2=0).

Proof: the b0 direct gate has the advanced child remaining r-1, so its unique 0LC halt at advanced r=0,Y=2 is exactly r=1,s=0. The enclosed b1 cases are all safe. In b5 the direct r=0,1,2 terminal languages and the four second-collision residuals of FundedFirstPhase give exactly the displayed criteria: at r>=1 the 1LC zero-second-slack case requires T3 to contain at least one further 200 block, equivalently k>=3. The classification of every other language is even. Each hypothesis was shown in section 2 or 3, not assumed from the initial clean vector. All three conditions are independent of unbounded deeper counter values. On the all-4 specialization the phase rows recover the old modulo-nine formulas.

## 5. Executable exact clock and diagnostics

[mixed-dirty-clock.js](mixed-dirty-clock.js) implements the proof with BigInt arithmetic, recursive partial clocks, and binary search on strictly increasing signed deficits. After the first collision it uses the fixed common prefix reductions (executing their bounded individual steps) and then either leading transport, a funded 200 continuation, or a second exact signed lift. It checks the literal run-list seam before every continuation; small terminal cases use the exact canonical stepper and a fail-closed 80-return guard. The returned count excludes a future undefined transition, as in the other clocks. A large counter or depth never causes numerical truncation. For the residual 200 clock the second lift advances the greatest permitted number of child odd steps, subtracting the three countdowns already executed; if a shortfall remains, the prior exact terminal proofs ensure a finite local finish. The implementation is not an independent formal proof of the underlying source transducer.

Reproduce with `node test-mixed-dirty-clock.js`. The deterministic sweep covers all 2- and 3-wrapper tag combinations, first slack 0..4, second slack 0 or 1 and terminal slack zero at depth3. It checks every partial state and cost, and selects representatives of every distinct collision proof cell (including the initial first tag and current tag) across these shapes. Results: 2,520 inner stacks, 163,800 partial/terminal clock checks, 4,362 distinct cells, 39,258 exact direct first-phase comparisons across all nine variants. Every endpoint, kind, successful canonical count, primitive cost and gate multiset agreed. There were 96 0LC and 42 1LC halt cases; all 30,534 non-LC comparisons reached even. Maximum direct steps inside the accelerated algorithm was 27. An additional seeded 1,000-case sweep at depths 2..4 also agreed. These comparisons are diagnostics of the algebra/terminal seam, not an extrapolation to arbitrary depth.

The new theorem is genuinely larger than the clean first-phase partition: an unbounded tag sequence need not be all 4, and zero-duration dirty wrappers are legal. Nevertheless the domain is not invariant under the first-even map. In a finite authentic 300-boundary diagnostic per variant, the new domain covered between 109 and 206 boundaries (including 56--102 dirty ones depending on variant); multiple inner underfunding and standalone interior tag 2 still occur. These observations are not all-time safety. The next missing quantifier is collision propagation through underfunded inner clocks and early-even tag-2 phases, or an invariant of the actual root avoiding the explicit LC conditions and all nonfunded halt regions. No full weighted Cover or Canonical37 decrement follows.
