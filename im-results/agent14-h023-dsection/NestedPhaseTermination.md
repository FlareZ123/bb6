# H023: termination of every unresolved admissible nested-gate phase

**Theorem (source-derived paper proof with kernel-checked arithmetic core).** In the six-shape admissible frontier grammar for the original H023 literal, a chain of large E gates connected exclusively by nested C/E/T redirects cannot continue indefinitely, even while creating and consulting arbitrarily deep new historical records. Either it exits the nested phase in finite time, reaches a halt/legacy/small-buffer exit, or has a future-buffer or T self-contact nonhalting certificate. This removes the unbounded-atlas escape left by the earlier [bounded historical-atlas obstruction](GateMass.md).

The new ingredient is the chronological genealogy of newly born Ezero and T contacts: **every C/E output scale lies on one of finitely many ternary rays inherited from the atlas at the start of the phase, and every new-record redirect is an approximate additive replay of an older output on such a ray.** The error is sublinear in mass; exact divisibility then forces strict mantissa descent at every sufficiently late upward scale jump. The arithmetic core is [NestedPhaseArithmetic.lean](NestedPhaseArithmetic.lean), locally kernel-checked in Lean 4.36.0-rc2 with standard axioms only. Source-to-history composition below uses the existing exact local source identities, not a fully kernel-checked authentic trace or shared-source Cover.

In particular, for a genuine admissible distinguished C(J), the scalar evaluator must eventually return to a strictly larger distinguished C(J') or produce an explicitly identified exit/certificate. Thus an infinite authentic trajectory that stays in the admissible grammar and has no such certificate necessarily visits infinitely many distinguished counters. The [prepared-halting density obstruction](../../results/2026-12-03-h023-periodic-safety-obstruction.md) then rules out regular safety invariants for that trajectory. This still does **not** show that the actual seed avoids B, legacy defects or the small-buffer parity exit, and does not decide H023 or BB(6).

## 1. Gate and frontier bookkeeping

Use the original-table reduction in [H023.lean](H023.lean), [Double.lean](Double.lean), and the [admissible grammar](AdmissibleFrontier.md). A large gate has eligible depth d=z-3=3 mod 4, even k>=4, scale N=(3z+2k)/2 and mass M=N-d. Its preceding I root has frontier F=1 mod 4, right frontier W=3 mod 4, and parameters P,q,m with k=P+q+1, d=m-4. Consequently

    W+F=2P+3+2q+m=2k+d+5,
    2M=2k+d+9=F+W+4.                         (1)

Index consecutive gates of an alleged infinite unresolved nested phase by i=0,1,..., writing d_i,N_i,M_i,F_i,W_i. By assumption d_i<=F_i (otherwise future-frame certificate), every contact is admissible and nested, and no T self-contact or prior future-frame certificate is available.

The [mass laws](GateMass.md) and exact frontier births give, with Wc the historical contact's right frontier and e the full-reset count:

    C/E: F_{i+1}=F_i+8,
         M_{i+1}=M_i+(Wc+1)/2+e,
         W_{i+1}=W_i+Wc-7+2e;
    T:   F_{i+1}=F_i+4,
         M_{i+1}=M_i+(Wc-3)/2,
         W_{i+1}=W_i+Wc-7.

Indeed C/E nested output goes through counter -> Z -> T -> I, with depth increments 1,5,2; T redirect goes through T -> I with increments 2,2. Protected prefix replay cannot introduce additional greater depths before an admissible contact. All authentic contact right frontiers are at least 10 by the [frontier monotonicity](FrontierMonotonicity.md) and the displayed contact words; hence M strictly increases and W increases by at least three per gate. In particular F_i<=F_0+8i and M_i,W_i tend to infinity.

Call a contact *old* if its depth is <=F_0, so that it belongs to the finite atlas at phase entry. During a nested phase the only new eligible births are Ezero and T; this follows from the C/E and T paths just listed. At a C/E output gate j, the new Ezero is born at F_j-6 and the new T at F_j-2. At a T output gate j, only the latter is born. Their recorded right frontiers equal W_j: Z -> T -> I does not change W, and the same is true of T -> I.

For every traversed T label at depth f, the output requests the fixed depth m-4 independently of the incoming tail. It is strictly less than f unless a certificate is available (see [TContactLoop](TContactLoop.md)): equality gives T self-contact, and a larger eligible depth would already have given the future-frame branch at the label's historical birth, since its I root is at f+2. Thus all T-only chains strictly descend. There are infinitely many C/E outputs in our alleged infinite phase; otherwise a final infinite T-only chain would contradict well-foundedness.

## 2. New record genealogy: only old rays and earlier outputs

Consider successive C/E outputs at gate indices i and u, so the intervening segment consists of zero or more T redirects followed by one C/E redirect. Write P=N_i, Q=N_u. There are exactly three cases.

**Old first contact.** If the first contact is old, every subsequent T pointer in the segment strictly descends and stays in the old atlas. The final C/E contact is old as well. Its positive fixed counter base Lc is one of the finitely many old C/E bases. Therefore

    Q=Lc*3^e,
    M_u=M_i+A+e,                                (2)

where A is the sum of the fixed T contact gains and the final fixed C/E contact gain. A is bounded by a constant A0 depending only on the entry atlas, since the finite old T chain visits distinct old depths. The first C/E output of the phase is also necessarily an old-base output: a T-only prefix starts with an old contact and strictly descends; no Ezero record is born until a C/E output.

**Direct fresh Ezero.** If there are no intervening T redirects and the C/E contact is fresh, it is Ezero from an earlier C/E output gate j<=i. That birth followed Z(q,2r+1) -> T(1,q,2r+1) -> I(3,q,2r+1). Its gate has k=q+4, d=2r-3, so its scale is q+3r+4, exactly the fixed receiving-counter base for that Ezero record. Consequently, with R=N_j,

    Q=R*3^a,  a=e>=0,
    M_u=M_i+M_j-(F_j+3)/2+a.                    (3)

The mass equation is (1) substituted in the exact C/E contact law. It is valid also for the immediately preceding C/E output.

**Fresh first T.** The first contact is the T record born at F_j-2 for some gate j<=i. If j=i, the request is a T self-contact, excluded in an unresolved phase. Hence j<i. Its fixed depth pointer is precisely d_j, the request of the gate following its own birth. Because all T pointers are fixed and strictly descend, the new path after this first T redirect follows exactly the historical T-only suffix from gate j to its next C/E contact. Let h be the C/E output of that historical suffix. It exists and h<=i, since i itself is a C/E output.

The receiving p,r of the final C/E counter are independent of the incoming k. The copied suffix receives a larger mass: the first T redirect gives M_i+(W_j-3)/2, exceeding M_j because M_i>=M_j and W_j>=10. At the same requested depth a larger mass is exactly a larger k (M=k+(d+9)/2), hence larger incoming j of the counter. Subsequent copied T gains are independent of mass. For fixed receiving p,r the full-reset stopping count is monotone in the incoming j: after e valid resets the residual j equals its initial value minus the common cumulative consumption of the reset sequence, and all full-reset thresholds are independent of initial j. Thus the copied reset count e_new is at least e_old. This is the general first-stop monotonicity lemma in the Lean module. If the copied path exits rather than returning a large nested gate, the infinite-chain assumption has already failed.

Set a=e_new-e_old>=0 and R=N_h. The copied final base is identical, so

    Q=R*3^a.

For the exact mass formula, let G denote the historical suffix's sum of fixed T gains and the final C/E contact gain, excluding the final reset count. Then M_h=M_j+G+e_old, while the copied output is M_u=M_i+(W_j-3)/2+G+e_new. By (1),

    M_u=M_i+M_h-(F_j+7)/2+a.                    (4)

This is the crucial replay identity. It holds for a T record born by an earlier T redirect as well as a C/E redirect; it does not require bounded T chain length or a bound on j.

Equations (2)-(4) are exhaustive. By induction on the C/E output order, every output N is a fixed old base times a power of three. Normalize each positive old base by removing all factors of three. There is a finite cap L>=1 on the resulting positive 3-free mantissas. No fresh record creates a new mantissa. This follows formally from ray_roster, fresh_Ezero_scale, first_stop_mono and the exact replay mass lemmas.

## 3. Frontier becomes negligible relative to mass

This step must address arbitrarily many T redirects, not assume a uniform T-chain length.

For any fixed gain threshold K, only finitely many T labels can have gain (Wc-3)/2<K. The old atlas is finite, and every new record's Wc equals a birth W_j which grows at least linearly in j. Let R_K bound the number of such low-gain T labels. A T-only block strictly descends, so it uses at most R_K low-gain labels, no matter how many high-gain labels it visits.

Independently, **C/E gains tend uniformly to infinity** along the alleged infinite phase. For a prescribed H, any contact with (Wc+1)/2>=H already gains at least H. All other C/E contact records are drawn from a fixed finite collection (again by increasing birth W); their bases have a finite cap L_H. At their outputs, N>=M tends to infinity, and N=base*3^e, so e>=H eventually. This establishes the uniform gain assertion even when the chosen depth is unbounded.

After a sufficiently late index, every C/E gain is therefore at least K*(R_K+1), and every high-gain T step gains at least K. In each T*CE block at most R_K low-gain steps need to be paid for by the final C/E gain. A prefix ending mid-block has a deficit of at most K*R_K. Equivalently assign debt equal to the count of low-gain T contacts since the last C/E, reset it at each C/E, and use the exact one-step inequality for M+K*debt. The Lean debt_growth and frontier_sublinear theorems prove this bookkeeping without real-number limit theory. As K is arbitrary,

    M_i/i -> infinity,    F_i/M_i -> 0.          (5)

In particular d_i/M_i -> 0 and N_i/M_i -> 1. The conclusion applies to all gates, including the C/E subsequence. It relies on the bounded number of low-gain labels per descending T-only block, not on all labels having large gain.

## 4. Divisibility forces strict mantissa descent

For consecutive C/E outputs i,u, in the old case (2) we have M_u<=M_i+A0+e. In either replay case (3),(4) we have M_u<=M_i+M_h+a<=2M_i+a (with h=j for (3)). Here the exponent e or a is at most log_3(Q), since its base is positive. As Q=M_u+d_u, (5) gives d_u/Q -> 0 and the logarithmic exponent divided by Q tends to zero. These upper bounds imply Q=O(P): for all sufficiently late outputs, the sum of d_u and the exponent is at most Q/2, so Q<=4P+2A0. Therefore F_u/P -> 0 and the exponent/P -> 0 too.

In all cases P<=Q+F_i by monotone mass. In the old case, Q<=P+A0+e+F_u. In a replay case, subtracting P=M_i+d_i and R=M_h+d_h from the exact formulas gives

    Q-P-R = a-kappa+d_u-d_i-d_h,

with kappa=(F_j+3)/2 or (F_j+7)/2. Since F_j<=F_i<=F_u, the absolute value is bounded by a+4F_u+4. Thus there is an integer error C (for example A0+exponent+4F_u+4) covering all needed inequalities, and C/P -> 0. In particular eventually 4 L^2 C<P.

The following elementary integer lemma is the decisive kernel-checked step. If two positive scales P,Q have 3-free mantissas <=L and |P-Q|<=C with 2LC<P, their largest common ternary power is >C, so P=Q. (Indeed P>LC and Q>=P-C>LC, so each scale's ternary power exceeds C.) Thus a downward jump satisfying P<=Q+C is impossible at late indices, and an old-case upward jump is impossible too.

For a replay upward jump Q>P with Q=R*3^a and |Q-P-R|<=C, suppose R<=LC. Then Q-P<=R+C<=2LC; applying the previous lemma with error R+C is valid because 2L(R+C)<=4L^2C<P. This contradicts Q>P. Hence R>LC, and both P and R have ternary powers exceeding C. Since Q-R is a multiple of R, P and Q-R are multiples of their common ternary power >C, and their difference has absolute value <=C. It follows that

    P+R=Q=3^a R,     P=(3^a-1)R.                (6)

As P>0 we have a>=1, and 3^a-1 is not divisible by three. Therefore the 3-free mantissa of P is exactly (3^a-1) times that of R, while the mantissa of Q equals that of R. Every sufficiently late strict scale increase reduces the positive mantissa by at least a factor of two. Equal scale preserves the mantissa, and a late decrease of scale is impossible. There cannot be infinitely many strict increases. But N>=M tends to infinity, a contradiction.

This last argument is the fully general theorem H023.NestedPhase.no_infinite_replay_scales, using explicit integer threshold 4*L*L*C<P, not a heuristic gap estimate or finite ratio test. It allows arbitrary earlier-output choices and reset exponents.

## 5. Consequence for the scalar H023 research problem

The six-shape grammar outside nested gates has only finite drains and transfers. After an ordinary U/V return, an odd internal transfer, or a counter low branch not leading to a nested gate, the established exact rules lead to a distinguished C, or one of the already explicit exceptional cases. All ordinary macro durations are positive finite integers. Together with this theorem, the admissible scalar transition to the next distinguished C or an explicit exit/certificate terminates for every genuine starting state in its stated domain. By [strict frontier monotonicity](FrontierMonotonicity.md), the next distinguished J strictly exceeds its predecessor.

This closes the previous question of an unresolved infinite nested phase using newly generated records. The remaining actual research task is now the strictly increasing distinguished-return orbit, including every B/legacy/small-z exit and the possible source-certified T/future-frame witnesses. It does not suffice to count finite successful returns. The new theorem does not prove a global primitive-score upper bound or show the actual seed remains in the admissible grammar forever. In particular, an authentic parity exit would require extending the grammar.

## Kernel evidence and reproducibility

Run Lean 4.36.0-rc2 on NestedPhaseArithmetic.lean (Std only). Exact Git blob e4aa11e8659c0f7f7629aa9f2730642b117b3609, SHA-256 e3dc80d77f0b066ca0b64fced7eb6b865f8da89cf1e761cf76cf6058bce871db, 15,813 bytes. All 13 printed axiom reports contain only propext, Quot.sound and optionally Classical.choice. No sorry or native oracle. The module checks the normalized ray roster, exact local bookkeeping, first-stop monotonicity, sublinear-frontier debt lemma, common-power exact-sum argument and final infinite-ray obstruction. The historical-source composition and asymptotic threshold application above are paper proofs. The original source reduction and local exact path theorems remain as documented in the dossier; no new CI or shared-source acceptance is asserted.
