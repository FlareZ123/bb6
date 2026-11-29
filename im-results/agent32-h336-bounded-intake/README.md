# H336: bounded halt intake without replaying the upstream orbit

Status: mathematical derivation; candidate Rocq source in Bounded273.v, not yet kernel-accepted. No Lean Cover or canonical-root removal asserted.

Target machine: `1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE`. Upstream: Yeyito777/bbchallenge-discoveries at 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b, bb6-holdout-2/kernel/{Rules273.v,Kernel273.v,Halts273.v,Chain.v}. The previously checked 523-job chain is an input, not recomputed here.

Write A(a,b,c) for the source section. The blank machine reaches A(0,1,0) in two ordinary steps. Let X=a+2b+c, k=floor(c/3), r=c mod 3. On a live low transition (c<3a+3), X increases by r+4; on a live high transition (c>=3a+5), X increases by 3. Therefore every live macro increases X by between 3 and 6. All reachable triples satisfy b=2 or b=1 with (c>=1 or a=0).

The exact drain cost for k successive drains is 4k(b+k)+5k. Put B=b+2k and A=a-k. The tail costs for r=0,1,2 are respectively A(4B+1)+6B+6, A(4B+5)+6B+14, A(4B+9)+6B+24; the r=0 special case A=0,B=1 costs 12, agreeing with the formula. For a high transition, drain k=a and reset in 6B+25 additional steps. A terminal transition drains k=a then costs 8B+27 (c=3a+3) or 8B+33 (c=3a+4) additional ordinary steps.

The source macro bounds imply the uniform cost bound 32(X+1)^2 for each live or terminal transition. Indeed k,b+k,A,B <= X in a low transition; k,b+k,B <= X in a high or terminal transition, with X>=1. Add the drain and tail estimates.

The existing upstream job checker requires X+6p < L=2^61 for each job of length p. Any verified live job increases X by at least 3p. Induction over the checked chain (including the last terminal job) therefore gives a finite N with iter N (0,1,0)=None and 2+3N<L. Every intermediate size is <=2+6N<2L. A bound on the ordinary raw halt count n is

    n <= 2 + L * 32 * (2L+1)^2,

hence n+2 < 2^193. This exceeds the reported exact count by many orders of magnitude but is safely below the known champion's 2^2600 lower bound. The result needs neither the 71-trillion-macro replay nor the reported raw count. It consumes the existing checked chain in the source logic; importing that chain into Lean remains a separate trust/proof obligation.

An independent finite simulator checks exact cost formulas in the small parameter range (cost-check.js). This is a debugging test, not the proof of the universal statement.

First-hole path (ordinary transitions first observed from blank), excluding the assigned A0 root: (1,B0),(2,C0),(3,D0),(4,E1),(5,F0),(7,E0),(9,B1),(14,C1),(20,D1),(196,F1). A1 is the only undefined slot. The source-accepted weighted Cover remains to be constructed; Raw9 membership must be checked against authenticated roster data.
