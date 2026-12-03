# 1LC residue-five classification at arbitrary depth

**Paper-level exact theorem, not source-Lean accepted and not an authentic blank-root decision.**

Use the notation of [OuterCollision](OuterCollision.md) and [MinimumSlackHalts](MinimumSlackHalts.md). Let k>=4, p=5^(k-1), m=9q+5 with 0<=q<=p-4. Every inner counter meets its ordinary clean threshold, and s_i is its excess over that threshold. Put s=s_1, v=s_2, w=s_3, u=s_4.

For the literal F0=1LC machine, the first odd phase from E(x) **halts if and only if s=v=0**. Otherwise it reaches a first even return without F1, with at most two F0 queries, both at gap 3. This classifies the entire indicated unbounded region including arbitrary nonnegative slacks: s>=4 follows from OuterCollision; 0<=s<=3 is the new part below. The halting direction is the earlier MinimumSlackHalts theorem. Here we prove the converse and exact clocks in the previously uncovered positive-slack branches. This is a first-phase classification, not a claim about later even phases.

## 1. Two signed collisions

Write r=p-1-q>=3, j=5q+2, n=6j, H=n+7. By the residue-five first collision, after 5j+5 odd returns the word is 3^H 1 3^Y W, with W=V_2(q) stripped of its leading run ell, and Y=D+s-1 where D=3r+1-(ell_final-ell). The exact cost of the 5j lifted returns is C_1(j)+j(10m+254)+135j(j-1), followed by 303+50n. As the last three child deficit increments are two, D>=7 and Y>=6. F0 at gap 3 costs 35+10H; eight common returns cost 660+80H and produce 3^(H+10)200 3^(Y-4) W.

Set h=H+7, M=D+s-4. This word is the third countdown of 3^h20 3^M W. The largest number of complete five-block lifts is j2=r-2 for s=0, r-1 for s=1 or 2, and r for s=3: the signed deficit before the last two child steps is D-4 and D-2, and the final one is D. The maximum endpoint deficit must be <=M+1, with prior deficits <=M. These follow from strict monotonicity and increments one or two. In particular j2>=1. Applying those lifts but subtracting the first three already executed countdowns gives 5j2-3 additional returns, at cost

    C_2(q+j2)-C_2(q)-10ell*j2
      + j2*(50h+10M+254)+135j2*(j2-1)-30h-135.

Write L=h+6j2 and T_i=200 3^s_i ... 200 3^s_k 2, with T_(k+1)=2. The endpoint is exactly 3^L followed by the word in the next table, using the terminal phase tags of MinimumSlackHalts:

| s | word after 3^L |
|---:|---|
|0|20 3 202 3^v T3|
|1|20 201 3^v T3|
|2|20 3 201 3^v T3|
|3|20 200 3^v T3|

Here the residual leading lengths are 1,0,1,0, obtained by subtracting the corresponding signed deficits from M+1.

## 2. First-even terminal maps

For every i, T_i itself has one even return, no F0 or F1. Write that output 20 Q_i and its cost c_i. Explicitly Q_(k+1)=32, c_(k+1)=37, and

    Q_i = 4 3^s_i Q_(i+1)
    c_i = 16+10s_i+c_(i+1).

The common scan on the 200 prefix, followed by leading-3 transport of 3^s_i, gives this recurrence. It is also the last-even step of the known full inner clean clock. Inductively Q_i has no leading 3 for i<=k. These terminal-tail identities involve no simulation horizon.

Define B(l,x,T) as 20 3^l 202 3^(x-1) T if x>=1, and 20 3^l 20 1 T' if x=0 and T=2 T'. The following local table completes the second collision when s>0; costs include the indicated leading transport. All intermediate returns before the endpoint are odd, and no F0 occurs.

| s | condition | additional successful returns | cost | first even endpoint |
|---:|---|---:|---|---|
|1|v=0|4|224+40L|20 3^(L+6)0 3^w T4|
|1|v>=1|4|220+40L|20 3^(L+5)20 3^(v-1) T3|
|2|all v|7|468+70L+10v+c3|20 3^(L+8+v) Q3|
|3|all v|4|220+40L|B(L+4,v,T3)|

To obtain the finite prefixes at L=0: for s=1 the successive costs 35,45,59 produce 3^3 211 3^v T3; the fourth costs 81 if v>=1, 85 if v=0 (consume the initial 200 of T3). For s=2 the costs 35,45,55,89,79,85 yield 3^(8+v)T3 in six odd returns, then its known terminal even. For s=3 the same first three costs 35,45,59 yield 3^3 210 3^v T3; its fourth return costs81 in both cases and gives B(4,v,T3). Each local expression follows by the common counted scan/decoder; none depends on the unspecified suffix beyond the displayed initial tags.

## 3. Secondary gate at zero first slack

For s=0, five further odd returns cost303+50L and give 3^K 1 3^v T3 where K=L+7. If v=0, T3 begins 200, so F0(t=2) consumes the gap and the next query is F1 at cost4K+6. This is the known halting family.

If v>=1, F0 occurs at gap3. The exact secondary-gate table is:

| v | w condition | additional returns from 3^K1 3^v T3 | cost | first even endpoint |
|---:|---|---:|---|---|
|1|0|9|658+90K+10u+c5|20 3^(K+10+u) Q5|
|1|1|11|989+110K|B(K+12,u,T5)|
|1|>=2|11|940+110K+10(w-1)+c4|20 3^(K+11)4 3^(w-2) Q4|
|2|all|8|539+80K+10w+c4|20 3^(K+9+w) Q4|
|3|all|10|850+100K|B(K+11,w,T4)|
|>=4|all|10|771+100K+10v+c3|20 3^(K+10)4 3^(v-4) Q3|

For transparency, the finite local reductions at K=0 underlying these rows are:
* v=1: the gate consumes the first 2 of T3 and costs39, yielding 34 3 0 3^w T4. Five common returns (31,55,65,75,89) give 3^6 21 3^w T4. If w=0, two returns (99,105) give 3^(10+u)T5. Otherwise one return95 gives 3^8 20 3^(w-1)T4. When w=1, apply the four-step B rule with tail T5 and x=u, adding 220+320; when w>=2 use the funded four-return wrapper with cost c4+320+10(w-1)+171.
* v=2: the gate and six common returns cost 35,31,55,65,79,89,95 and give 3^(9+w)T4. Then use its terminal even.
* v=3: the gate and eight common returns cost 35,31,55,65,79,85,105,115,129 and give 3^10 210 3^w T4. The next return costs151 and gives B(11,w,T4).
* v>=4: the existing 1LC gate plus eight normalization returns cost695 and give 3^10 200 3^(v-4)T3. The 200 clock with r=0 completes with cost c3+100+10(v-4)+16.

All the fixed-prefix costs above follow from the exact scanner and decoder (section-1LC.md, section-1LC.js); a leading 3^K adds 10K per successful return. The rows use only the explicit leading markers of T3/T4 and, when needed, T5=2T' (including T5=2 at k=4). No unknown suffix symbol is tested. For v>=1 there are no additional F0/F1 after this gate and before the listed even endpoint. This proves the claimed converse, exact clocks, and first-event classification.

## Evidence and executable

[low-slack-1lc.js](low-slack-1lc.js) implements the two partial clean clocks and tables, calculating the terminal Q_i,c_i with a single exact RLE section. [test-low-slack-1lc.js](test-low-slack-1lc.js) compares exact configurations, successful return counts, primitive costs and gate multiplicities against the separate signed borrowing driver. All 4,032 deterministic comparisons passed: k=4..6, r in {3,4,5,6,12,floor(p/2),p-1}, s=0..3, v=0..5, w=0..3 and u in {0,2}, with deeper slacks 3. These checks are diagnostics; the proof uses the arbitrary-tail identities rather than extrapolation.

Remaining cases q=p-3,p-2,p-1 (r<=2), k<4 and the other outer residues/variants are not asserted by this theorem. The authentic blank orbit may leave the clean-vector regime. No machine-level Cover or global bound follows solely from this prepared-family result.


## Endpoint corollary: q=p-1

For k>=3 and m=9p-4 (q=p-1), the first phase halts **iff s_1=0**, independent of all remaining funded slacks. Indeed the residue-five first collision and its five common returns now have r=0, D=1, Y=s_1, W=T_2. The exact endpoint is 3^H 1 3^s_1 T_2. If s_1=0, the known immediate F0(t=2) followed by F1 gives the halt. Otherwise apply the secondary-gate table of section 3 with K=H, v=s_1, w=s_2, u=s_3 and every T_i,Q_i,c_i index decreased by one. The proof uses T_2 and T_3 as nonempty 200 tails, guaranteed by k>=3, and permits T_4=2. This yields an exact first even with only one F0(t=3), all costs and counts obtained by the same table. In particular it closes the endpoint q=p-1, which was deliberately left outside the main theorem; q=p-3,p-2 remain distinct. Diagnostic: all 384 cases k=3..6, s_1=0..5, s_2,s_3=0..3, deeper slacks 2 matched halt iff s_1=0 and the stated positive-slack gate count.
