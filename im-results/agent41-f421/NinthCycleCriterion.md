# Exact ninth-cycle classification for the normalized F421 family

For a tertiary positive horizon t>=4, put S=t, M=2(t+1), and use the exact normalized family of TertiaryNormalized.md. Write d_j for the number of row deletions in the positive step into time j, and A_{t+1} for the number of w=2 rows at time t (equivalently the first-drain deletion count in the next positive step, or in the final zero crossing). The next-secondary countdown is 2t+1, so nine decrements are in range.

**Theorem (paper derivation).** The first nine flexible secondary cycles are safe, except exactly when

    d_{t-2} >= 2,    d_{t-1}=d_t=0,    A_{t+1}=1.

In the exceptional case the first eight cycles are safe and the ninth has an odd terminal failure at the last old row (immediately before the zero birth). Its original length is 18B-1 at positional scale B, and at the ninth scan its length is H-1 with H=2B. This is a guard obstruction, not a primitive-machine halt.

This reduces the ninth-cycle question at the authentic t=2^8214-1 to four local event counts, with no need for the endpoint list or paired coordinates.

## Proof

Use the age-ancestry bound v>=14(c-1)+4+2a for each retained old zero-crossing row, where a=t-id, and P=Bv+1-c. The two fixed far rows are protected through nine cycles. Every c>=2 row is also protected by P>=18B+3 except possibly c=2,a=0,v=18: for c=2,a>=1, v>=20; for c>=3, v>=32; and for c=2,v>=19, B>=4 suffices. Thus the sole possible non-four-divisible weak row is the last old row with c=2,v=18. All c=1 rows are four-divisible. If the weak row does not exist, the mixed-four induction proves nine safe cycles.

### When the weak row exists

The last old row is the previous positive birth at time t, with c=1 before the zero crossing. It can acquire c=2 only by one immediately preceding c=1 deletion in drain A. If f=2^d accounts for earlier A deletions, its zero-crossing credit is

    v_out = f[(v_prev+2)+2(v_last+2)]-2.

Since v_prev>=6 by age, and v_last>=4, equality v_out=18 requires f=1, v_prev=6, v_last=4. The last birth has v_last=4 precisely when d_t=0. The deleted previous row must have age 1, hence ID t-1; since d_t=0 its preceding birth had v=4, hence d_{t-1}=0. Conversely these two event-free steps give w=2,v=6 at ID t-1 and w=5,v=4 at ID t, so if A_{t+1}=1 they merge with v_out=18 and c=2. Therefore the weak row exists iff d_{t-1}=d_t=0 and A_{t+1}=1.

### A weak row fails iff every earlier row has full nine-cycle budget

Let its scale be B. Before this row, every c>=2 row has the protected nine-cycle budget and the c=1 rows have P=B_i v. If all preceding c=1 rows satisfy v>=18, every preceding row survives the first eight cycles at maximum threshold 2B_i. At cycle nine, all preceding deletions are full (P=2B_i), so each threshold still doubles, even at a deletion. The weak row enters with P=18B-1-16B=2B-1, which is odd and terminal: failure.

Otherwise choose the first preceding c=1 row with v<18. All rows before it have full nine-cycle budget, so it deletes at ceil(v/2)<=9. If it deletes by cycle eight, the weak row has lost at least one preceding row by cycle nine, and its incoming threshold that cycle is at most B instead of 2B. This saves at least B total and leaves it protected. If it deletes at cycle nine, necessarily v=17; its residual is B_i, not 2B_i, and the outgoing threshold is 3B_i instead of 4B_i. Subsequent threshold updates increase by at most a factor two, so the weak row receives at most 3B/2. This saves at least B/2, and since there is an earlier head row, B>=8, leaving at least 3. In either case all preceding rows are safe by the mixed-four argument, the weak row safely survives, doubles the outgoing threshold, and the remaining suffix (the zero birth and subsequent births) is four-divisible. This proves nine safety.

### Eliminate the paired data from the shield condition

For any positive row of age a>=5 with c=1, v>=18. If a death occurred at its birth then v_birth>=8 and v grows at least 2 per cycle. Otherwise birth is w=5,v=4. To survive two subsequent cycles it must experience an earlier deletion in its first cycle: absent this, w becomes 2 and is deleted in the second cycle regardless of other events. The first cycle with an earlier deletion gives v>=12, and subsequent cycles add at least 2. Thus either route gives v>=18 at age>=5. A surviving c=1 row retains at least this credit at zero crossing.

Assume the weak pattern. If d_{t-2}=0, row t-2 has w=5, becomes 2 at t-1, and must delete at t: contradiction. If d_{t-2}=1, its birth (w,v) is (7,8), (8,9), or (9,10) for A, B-one, or B-two respectively. The A case forces deletion in the second event-free step, and B-one creates an additional A deletion at zero crossing. Only B-two is possible. Its row reaches w=3,v=14 at t, has c=1 (the preceding birth survived the positive step into t-2, and no later deletions occur), and remains unchanged at zero crossing. It is the shield v<18.

If d_{t-2}>=2, row t-2 has v_birth>=16 and v>=20 at t. Surviving rows t-3 and t-4 experienced all these deletions before them (the last old birth t-3 always survives, and no other old rows occur after t-4), so their credits multiplied by at least 4 and exceed 18. Older c=1 rows have age>=5 and the preceding bound. Row t-1 is the deleted one; row t is weak. There is no shield. Hence the weak row fails precisely for the stated four-count condition.

## Evidence and limits

`node ninth_cycle_criterion.js 4096` compares the criterion against direct full-list nine-cycle checks at every t=4,...,4096. All 4,093 matched; 392 exact failures, 508 weak cases of which 116 were shielded. Every failure had P=H-1 at the last old row on cycle nine. Among t=2^e-1 for 3<=e<=12 only e=9 and e=10 failed. These small parameterized examples do not predict the authentic e=8214 event counts.

The theorem is an arithmetic paper proof on the previously source-projected normalized family, not yet kernel-accepted. Its main value is the exact small event-count certificate and a fully specified obstruction shape for designing a source transition across the exception. The authentic recent counts are still unresolved. No F421 decision or BB(6) bound claimed.
