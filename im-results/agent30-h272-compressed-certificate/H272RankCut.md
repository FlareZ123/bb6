# Two-sided rank-cut bound for H272 (Agent 30)

**Status (2026-12-02):** unconditional source-certified weighted Cover at B>=2^280, [accepted Lean run 46978723143](https://github.com/FlareZ123/bb6/actions/runs/46978723143). All seven offset checks, noncanonical reset sweep, crossing reduction, positive-clock raw-to-macro converse and original-source Cover are now kernel checked. See [the theorem and proof summary](../../results/2026-12-02-h272-two-sided-rank-cut-agent30.md). Authentic halting and the exact count are not asserted.

Let (S=a+b), (A=a+6), (Q=4^{44}), and (C=7Q-4^{14}=2166395068749415480805031936). The certified terminal basin straddles C with margins exceeding 33 million in both directions. Let (L=2166395068749415480603705096), (H_0=2166395068749415480838586116). Existing H272BasinSource proves canonical resets at a=6, S=3 mod 4 or a=22, S=0 mod 4 within [L,H0-281] lead to the verified terminal. The noncanonical a=6, S=1 mod 4 case can be mapped to the canonical a=6 case by D^87 W (rank increment 274), then D^87 X. The uniform sweep is now source checked in H272CutCrossing.

## Arithmetic cut lemma

Every live macro increments S by 3..20 and flips rank parity. Outside reset outputs, two successive macros starting at odd rank are DD, UD, VD; the exceptional b=3 to b'=2 branch must reset on the following macro. Put e=0 for DD and e=1 for UD/VD. A pair maps (S,A) to (S+d,4A-2eS+c), where (d,c) are (6,0), (10,10) at S=3 mod 4, or (14,26) at S=1 mod 4. Invariant A is even and 12<=A<=S+5.

A hypothetical finite halting orbit extending beyond the basin either enters a reset in its interior (hence terminates at the already certified endpoint), or must contain an odd-rank center S=C+eps with eps in {1,3,5,7,9,11,13}, flanked by 44 such pairs on each side. Indeed take the first odd-rank pair boundary at or above C; the maximum pair stride is 14 and the basin margins exceed the 616-rank excursions of each 44-pair window.

### Forward bound

Let f_i be the forward pair bits, indexed chronologically from 0 to 43, and F=sum_i f_i 4^(43-i). Write F=G*4^30+R with 14-digit G, 30-digit R, both base-4 digits 0 or 1. Put u_i=S_i-S, so 6i<=u_i<=14i. Let E=sum_i (2 f_i u_i-c_i)4^(43-i). Then

    Q A = A_end + 2 S F + E
    A = 14 F - 2 G + k
    Q k = A_end + 2 eps F + E - 2*4^14 R.

We have 0<A_end<7Q, 0<=3F<Q, 0<=3R<4^30, -9Q<=E<=4Q. The latter follows from the per-step recursion E'=4E+2 f_i u_i-c_i: stronger inductive bounds are -9*4^i+9<=E_i<=4*4^i-10i-4. Consequently -10<=k<=20, k even. (The conservative integral endpoints intentionally include slack.)

### Backward congruence and exhaustive carry recurrence

Let e_j be the reverse chronological bits of the preceding 44 pairs, with v_0=0 and v_(j+1)=v_j+d_j, where d_j is determined by e_j and preceding rank residue eps-2(j+1) mod 4. For e_j=1 let D_j=-2eps+2v_(j+1)+c_j, otherwise D_j=0. The inverse pair identity yields

    A = Q*A_start - 14Q*sum_j e_j 4^j
        + sum_j (D_j+2*4^14*e_j)4^j.

Thus A minus the last sum is an even multiple of Q. Index f from the least significant digit of F, and g from the least significant digit of G (g_j=0 for j>=14; f_j=g_(j-30) for j>=30). Begin carry=k. At each position j, choose e_j and (only if j<14) g_j; the forward digit is forced by exact divisibility by 4:

    x = carry - D_j - 2*4^14*e_j - 2*g_j
    f_j = 0 if x=0 mod 4, otherwise 1
    carry' = (x+14*f_j)/4.

Discard odd carry at every level, including the final one. The parity condition is necessary since the remaining digit terms and the terminal quotient are even. The high-digit equality is enforced at j>=30. The implementation uses the equivalent delayed form, subtracting 2*e_(j-14) rather than the whole 2*4^14*e_j; the carries differ by an even integer representing the not-yet-consumed delayed digits. No possible witness is discarded by this reformulation.

## Exact computation

Run `node rank_cut_sieve.cjs`. All tape coordinates and Cantor numbers use BigInt; the small carry, rank increment and bit-mask arithmetic is exactly representable in JavaScript Number (44-bit masks, bounded small carries). The forward pair check is repeated on each reconstructed center; all forward-compatible leaves also pass the backward guard check.

| eps | DFS visits | carry leaves | valid leaves | distinct centers |
|---:|---:|---:|---:|---:|
|1|9117966|16|4|2|
|3|11999986|16|6|3|
|5|9381438|18|0|0|
|7|9688786|18|6|4|
|9|10329506|10|2|1|
|11|10195568|18|0|0|
|13|10791650|34|10|3|

All 13 distinct compatible centers either reach the existing certified reset basin (10 centers, within 108 macros) or the invariant divergent ray b=2a+18, a>=14, a=2 mod 4 (3 centers, within 3 macros). The ray's unboundedness and impossibility of a finite terminal are already Lean checked in H272BarrierObstruction. The exact candidate list and forward words are emitted by the script. Since the backward compatibility is not actually needed to classify the carry leaves once their forward guards are checked, a smaller kernel checker can omit it.

## Consequence (original development, now discharged)

If the arithmetic cut lemma, exhaustive finite sieve, and noncanonical reset sweep are kernel verified, then any finite terminal reachable from (6,1) has rank <=2^91: one before the cut is small, any after the cut must be on the certified suffix or contradict the divergent-ray theorem. This is sufficient for a weighted upper bound 2^280 using the existing residual cost bound and the exact clock equation. There is no need to identify which of the possible outcomes occurs on the authentic blank orbit. A source-level finite halt must imply existence of a finite arithmetic terminal; prove by iterating the sound positive-cost macro simulation and contradiction with the fixed finite source halt time. The previously checked exact endpoint theorem alone is insufficient to establish this converse.

All the stated proof obligations are discharged by H272CutFull.cover, run 46978723143. No global parent decrement is claimed. The exact Raw133 adapter is separately accepted, run 46977926437.
