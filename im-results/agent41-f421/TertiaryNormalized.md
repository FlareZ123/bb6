# Exact positional and ancestry quotient of the paired tertiary recurrence

**Status:** new algebraic derivation of the exact paired head recurrence used in `F421PairedProjection.pIter` and `zeroHead`; the direct source projection of this epoch was established by `F421PairedSource`. The new quotient is a paper proof, with 5,001 positive steps and 5,001 separate zero crossings checked against an independent BigInt transcription of the old physical-coordinate recurrence. The whole authentic endpoint at S=2^8214-1 is still symbolic. No F421 verdict, global Cover, or new kernel acceptance is claimed.

## 1. Positional normalization

In far-to-near order, row i of the nonfixed paired head stores u_i and q_i. Put s_i=2^i. From the seed (u,q)=(5,15), maintain integer triples (w,v,c) such that

    u_i = s_i w_i,          q_i = 4 s_i v_i - c_i,
    w_i >= 2,              c_i >= 1,           v_i >= 4 c_i.

Here c_i counts ancestral birth IDs; start with (5,4,1). This strengthens the previous divisibility by 2^(i-1) and preserves the second coordinate actually used for the next-secondary P-runs.

For a physical drain with accumulator H and merge carry r, suppose j output rows and d deletions have occurred. The next input has index i=j+d. Define f=2^d, h=H/2^j. Comparing u_i<=H becomes f w_i<=h. Deleting adds f w_i to h and doubles f; surviving emits w'=f w_i-h and doubles the physical scale, leaving h and f unchanged. Start f=1,h=2. Since f<h<=2f and w is positive, deletion is exactly w=1, or w=2 and h=2f. The strict lower and upper bounds on h are preserved: after a deletion h'=h+fw, f'=2f, and f'<h'<=2f'. No other w can be deleted. This proves exact normalization by induction, without computing huge positional powers.

## 2. First and second drains are different

Every input of the first drain has w>=2. Thus it deletes exactly w=2, always at equality, and h=2f throughout. For input index i its physical accumulator is exactly H_A(i)=2^(i+1), regardless of deletion history. The terminal A=2^(n+1) for input length n.

A surviving input w becomes w_A=f(w-2). In the second drain let g=2^(number of B deletions), j=2^(number of B deletions with w_A=2). Then h_B=g+j. Initially both are 1. If w_A=1, delete and double g, keeping j; if w_A=2, delete precisely when g=j and double both. Otherwise survive. This follows from the previous criterion and h_B=g+j. Equivalently the physical B accumulator after processing k A-rows is 2^k+2^(k-d1), where d1 is the number of B-deleted ones. If the A-output length is a and the final B-output length b,

    A = 2^(n+1), B = 2^a + 2^(a-d1).

The B-one deletions are original w=3 before the first A deletion; the B-two deletions are original w=4 before any A deletion or w=3 after exactly one A deletion, provided no earlier B-one deletion occurred. Thus the complete deletion mask is determined by the ordered small values 2,3,4, with number of A deletions capped at two and a flag for a B-one deletion. Large values affect affine outputs, not this mask.

## 3. Full paired-coordinate quotient

Transport adjusted q+c rather than q. A deleted row transfers q+4u and its ancestry count to the next survivor; on a surviving row q increases by 4H and the carry. All adjusted values are divisible by 4 times the current output scale: this follows from initial q+c=16 and induction over the drains. The following single pass is exact. All counters and entries are nonnegative integers; f,g,j start at 1, R_A,R_B,C_A,C_B at 0. R's are adjusted merge credits divided by 4 times the corresponding current output scale, C's unscaled ancestry counts.

For each (w,v,c):
1. Set V_A=f(v+2)+R_A. If w=2, set R_A=V_A, C_A+=c, f*=2, and continue.
2. Otherwise W_A=f(w-2), N_A=c+C_A; reset R_A=C_A=0.
3. If W_A=1, or W_A=2 and g=j, set R_B=g(V_A+W_A)+R_B, C_B+=N_A, g*=2; also double j for the W_A=2 case. Continue.
4. Otherwise emit

       w' = g W_A - g - j + 1,
       v' = g V_A + g + j + R_B - 2,
       c' = N_A + C_B,

   then reset R_B=C_B=0.

The +1 and -2 implement pShift: physical u+=s, q-=8s. Both subtractions are exact: for a B-survivor the drain additions to q alone are at least 16s, and g W_A>g+j.

At the end of a positive step append

    w_new = 1 + 2fg + g + j
    v_new = 4fg + g + j - 2 + g R_A + R_B
    c_new = 1 + C_A + C_B.

Indeed the source a=8*2^n-1, exact A,B and final scale N=2^b yield the stated v_new from (a+1)+4(A+B)-8N plus adjusted residual carries. A-carry converts to B-output units by g=2^(a-b); new w is 1+(A+B)/N.

For the final zero crossing, stop after A and emit each A survivor as (W_A+1,V_A-2,N_A), append

    w_new = 1 + 2f,    v_new = 4f-2+R_A,    c_new=1+C_A.

The same derivation with B absent gives exact `zeroHead`.

## 4. Authentic invariants and terminal-carry elimination

Initially w=5; all survivor outputs after shift have w>=2 and each positive birth has w>=5. The last row of every positive input is the preceding birth. Therefore the last row survives A (w>=5) and B (W_A>=3). **Both terminal merging carries vanish for every positive step of the actual head recurrence**, and the A carry also vanishes at the final zero crossing. This includes ancestry residuals, with no numerical horizon assumption.

Consequently new births always have c=1 and positive formulas reduce to (1+2fg+g+j,4fg+g+j-2,1). The zero birth is (1+2f,4f-2,1). Its physical P-run is exactly 16*2^n-8*2^a, where a is the A survivor length; it is divisible by 8*2^a.

For other rows v>=4c is preserved: each adjusted input q+c is at least 16*inputScale*c. Merging moves it only to a lower or equal positional scale. A surviving group adds 4H_A and 4H_B, at least 16*finalScale together, then subtracts only 8*finalScale. The new birth has v>=4 by f,g,j>=1. At zero crossing, single A addition is at least 8*finalScale, exactly covering shift, and birth v>=2. Thus zero endpoint has v>=2c everywhere, retained old groups still v>=4c.

Every deletion merges into the next row; births append a fresh ID. Ancestry classes are ordered contiguous intervals of birth IDs, with total c=t+1 after t positive steps and t+2 after zero. Their lengths give the exact parity of all next-secondary P-runs:

    P_i = q_i+1 = 4*2^i*v_i + 1 - c_i.

The source P list is the two fixed far values followed by these P_i, so its positional scale B_i is 4*2^i. Congruence P_i+c_i-1 = 0 (mod B_i), and P_i odd iff c_i even, holds for the authentic symbolic epoch independently of S. This isolates the obstruction to merged ancestry intervals and gives a stronger exact representation than the P-only physical list. It does not establish that intervals have odd lengths or every flexible secondary cycle is safe.

Augmented credit z=w+v is conserved through each drain except merging and positional rescaling: A survivor has z_A=f z+R_A, B survivor z_B=g z_A+R_B. The shift decreases z by one. An entirely protected prefix w>4 evolves by w-=3,v+=2,c unchanged, with suffix normalized recurrence independent of that prefix. Skip k positive steps whenever every prefix w>3k+1. Both properties are useful for compressed symbolic evaluation.

## 5. Reproduction and remaining task

`node tertiary_normalized.js` compares the new single-pass quotient with old physical paired recurrence at every positive step and corresponding hypothetical zero crossing from the actual head seed, through 5,001 of each. Maximum length 612; maximum normalized w/v/c bit lengths 31/36/7. Physical coordinates would instead include positional factors, reaching hundreds of bits. Tests corroborate, not prove the astronomically large S.

Next: formalize scale lemma, first-drain terminal clock, second-drain clock and ancestry transport; use small-value deletion transducer and protected-prefix affinity to find symbolic head at S=2^8214-1 or an invariant sufficient for following secondary phase. Whole list can grow linearly in tertiary time, so merely running improved per-step algorithm to S is not a solution. [ArbitraryBarrier.md](ArbitraryBarrier.md) handles actual parity exceptions when a source frame can be identified.
