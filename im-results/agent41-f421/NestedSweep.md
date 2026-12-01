# Nested even-terminal recovery and symbolic 57-row sweep

**Status:** exact conditional symbolic source continuation for the constructed B=256 frame of SandwichRecurrence.md. This is not a blank-tape reachability claim, a Lean-checked theorem, or a global F421 decision.

## 1. Uniform protected-prefix theorem

Use the short-Q gadget of NinthObstructionRecovery §3 with marked near list N of width n, leaders (1,2^n), and all-marked farther list F of width f. Rows are indexed far-to-near. Write s_i=2^i. Suppose:
- N has q_0=0 and q_i>=1 for i>0.
- The first d>=2 rows are protected, and p_i >= 2+(H+1)s_i for i<d.
- Each remaining row has p_i+1=s_i*w_i for an integer w_i>=2.
- Every F row has q_i>=2 and p_i>=2s_i.

Then, if H>=K=2^f-1, all K gadget rounds exist, preserve the opaque suffix, and clear F with p_i'=p_i-2s_i+1, q_i'=q_i+s_i. The exact near endpoint is the K-th iterate of gadgetScalar, irrespective of how many near births and deletions occur.

Proof: at each short drain, a protected row has positive residual p_i-(2s_i-1)>=3 as long as H_remaining>=1. All protected rows survive, retain their ranks, and after the full round lose exactly s_i. Each normalized row has residual (w_i-2)s_i. It either deletes (w_i=2) or has residual >=s_i>=4. Its compressed rank j still satisfies j>=d and its new normalized weight is 1+2^(i-j)(w_i-2)>=2. New births have normalized weight 1+2^(n+1-m)>=3, where m is the number of survivors. Q positivity follows directly from Qbar_j>=q_i+s_i, j<=i; at rank zero Qbar_0=1 and q'_0=0. The birth has q'_new>=2^(n+1)-1-2^m>=2^m-1>=1. Leaders are restored by the gadget formula. Thus all near guards persist by induction. The ordinary far carry decrements the f-bit marked counter; there are exactly K such carries. In the complete sweep each row receives 2s_i-1 P visits and s_i Q increments, so no P is exhausted and the nearest far P is at least two immediately before every carry. The local gadget identity therefore applies K times. This proof does not compute the near iterate.

If additionally H>=K+1 and all final far P>=2, the near short drain and strict inner drain of the (K+1)-st crossing are also safe. If the opaque suffix realigns as P0P^(Y-1) stail(X,U), Y>=2, where the clear rows preceding the first marked X and that marked target have Q,P>=2, the double-bridge identity of NinthObstructionRecovery §6 gives the next sandwich and decrements that X counter. Rows after the target can be arbitrary opaque U. This is a uniform theorem, independent of the original seven-row gadget or a fixed f.

## 2. Concrete nested obstruction

At B=256, the ordinary two-sweep continuation in SandwichRecurrence fails in its second sweep at zero-based round 18. The failed parity test is at near row 57, with even P=288230376151711742 and cap=288230376151711743. **This is not a halt.**

Starting from the last successful guarded frame, apply twelve exact compressed operations using frontier_pair_rle.js. They consist of four maximal safe carry blocks and eight frontier returns; the original secondary tail is untouched throughout. The result is a short-Q gadget with leaders a=1, b=2048, n=11 and f=57. The first ten near P values, in far-to-near order, are

    42802210858529193976
    27670116110564327420
    64563604257983430649
    147573952589676412917
    221360928884514619374
    221360928884514619358
    295147905179352825791
    295147905179352825727
    147573952589676412671
    295147905179352825343

The last near P is 2047, exactly 2*2^10-1, hence its normalized weight is 2. The protected horizon is

    H=min_i<10 floor((p_i-2)/2^i)-1
     =576460752303423485.

All 57 marked farther rows meet the uniform theorem's P and Q budgets; their minimum final P is 5761. Consequently a complete

    K=2^57-1=144115188075855871

gadget-round sweep is certified by induction (not simulated). In particular H>K+1. The source continuation is enormous even in this modest constructed scale; merely increasing the scalar replay cap cannot address it. The near endpoint remains a symbolic iterate, but the complete far endpoint is explicit.

## 3. One more nested crossing

The opaque remainder at this new gadget begins P Q^1267 Z P^717 11 Q^504 ... . By the identity Q^h0=0P^h, it can be realigned to

    P0P^1267 Q^718 P^505 Q^361 P^384 Z Q^86 P^64 U

with arbitrary remaining suffix U. This exact prefix is checked by the pair-RLE implementation without expansion. It matches the second bridge of the next post-sweep crossing with Y=1268, and three local secondary rows (718,505,clear), (361,384,clear), (86,64,marked). They satisfy the required positive budgets.

The (K+1)-st gadget crossing therefore exists symbolically and yields another barrier sandwich, with explicit middle
    p'_i=q_i(F)+2^i,
    q'_0=0,
    q'_i=p_(i-1)(F)-2^i (i>0),
and separator h'=p_(f-1)(F)-2^f=1080863910568919037.
Its new terminal P has Y'=1267 and local secondary rows (718,504,marked), (361,383,marked), (87,64,clear). The rest of the original opaque suffix is untouched. Its middle satisfies the two-sweep theorem's full budget, and its separator meets h'>=2*(2^57-1)+4. The new near list is the clear inner drain's decremented output; it is not materialized. Thus this instance of the nested obstruction leads to a second enormous two-sweep problem of exactly the already-derived sandwich form, rather than a new fatal boundary.

## 4. Reproduce

Run `node nested_sweep.js` in this directory. The script constructs the B=256 synthetic ninth frame, advances its guarded recurrence, reproduces the specified failed guard, executes the twelve exact compressed operations, checks the protected theorem's numeric premises, and prints the symbolic endpoint including the next sandwich. It never evaluates the 2^57-1 rounds. The generic pair-aligned RLE scanner is separately tested by `node frontier_pair_rle.js`: 2,000 randomized inputs agree with the independent SLP scanner on words, source clocks, and F1 detection. Its finite transducer audit bounds pair-run transients by two and confirms 35 fixed-pair loops. A finite sample of the initial nested trajectory (3,000 operations, no original-tail touch or F1) is only a sanity check; the symbolic protected-prefix induction, not this replay, proves the huge interval.

## 5. Remaining obstruction

This is a reusable conditional recurrence theorem plus a successful nested recovery for one previously failed constructed case. It does not show that the other parity-failure configurations have this recovery shape, that the authentic S=2^8214-1 trajectory meets these conditions, or that the symbolic next sandwich's near guards hold. The next task is to propagate near budgets through the protected recurrence and the next sandwich without expanding the near list. No new unconditional BB(6) bound follows.
