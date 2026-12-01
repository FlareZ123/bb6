# Near gadget lifetime and ancestry-credit reduction

**Status:** exact arithmetic reduction of the protected short-Q recurrence (NestedSweep.md §1), not a new kernel-checked source theorem. Reuses the already-formalized lifetime recurrence of F421SecondaryLifetimes.lean. It does not evaluate the astronomical near iterate.

## 1. The normalized tail is the old lifetime system

Suppose d protected farthest rows survive the whole horizon. For each remaining near row of rank i=d+j write p_i+1=2^i(x_j+1), x_j>=1. Let D_j be the number of earlier normalized rows deleted in the current short-Q round. By the gadgetScalar formula, a normalized row deletes iff x_j=1; otherwise its new weight is

    x'_j=(x_j-1)2^D_j.

The appended birth has weight 2^(D+1), D total deletions. Thus the normalized suffix is exactly F421SecondaryLifetimes.advance, with no change of recurrence or additional parameter. In particular with M_t=sum_j 2^j*x_j at time t and ell_t the suffix width,

    M_(t+1)=M_t+2^ell_t+1.

The protected rows retain their ranks, p_i(t)=p_i(0)-t*2^i, q_i(t)=q_i(0). For the nested 57-row example, d=10 and the initial normalized suffix is exactly [1]. Therefore all near P coordinates after the 2^57-1 sweep are obtained from the one symbolic iterate advance^(2^57-1)([1]) and ten affine protected rows. No separate short-Q P recurrence needs to be evaluated.

## 2. Q coordinate is additive ancestry credit

Define c_i=q_i+2^i at each current rank. The short gadget formula gives for a retained row with output rank j, old indices (i_(j-1),i_j] comprising the deleted predecessors plus that retained row,

    c'_j = sum_(i=i_(j-1)+1)^(i_j) c_i.

The appended row receives the trailing deleted rows' credits plus one new birth credit 2^(n+1)-1, where n=d+ell_t is the old near width. Every initial row and every new birth therefore has a permanent integer credit, and the current rows partition all their birth IDs into contiguous intervals. A deleted row merges to its next survivor, or to the newly appended birth; a retained row has its own ID as the last member of its interval. The protected prefix has fixed singleton ancestry.

For a new birth at time t+1 its credit is

    2^(d+1)*2^ell_t - 1
      = 2^(d+1)*(M_(t+1)-M_t) - (2^(d+1)+1).

Hence a contiguous interval of new birth times [u,v] has exact credit

    C(u,v)=2^(d+1)*(M_v-M_(u-1))-(2^(d+1)+1)*(v-u+1).

An interval that includes initial rows adds the sum of those initial credits, and uses the displayed formula only for its positive birth IDs. This gives q_i from two lifetime mass queries and one ancestry-interval query, not by evolving Q each round. The total identity is

    sum_i(q_i(t)+2^i)
      = sum_i(q_i(0)+2^i)
        + 2^(d+1)*(M_t-M_0) - (2^(d+1)+1)*t.

## 3. Congruence and ancestry parity

A current group's rank never exceeds the birth rank of any ancestor: merging into the next survivor shifts that survivor to the position of the surviving prefix before the group, no greater than any member's old position. The new birth rank is no greater than the old width used for its credit. By induction every new ancestor's credit in a group at rank i is congruent to -1 modulo 2^(i+1). For a group of c new ancestors and no initial ancestors,

    q_i+2^i ≡ -c (mod 2^(i+1)),
    q_i >= c*(2^(i+1)-1)-2^i.

In particular the Q parity of a nonzero-rank row is precisely its ancestry-count parity. In the nested example the one exceptional initial normalized row starts with credit 295147905179352825343=2^68-513; its ancestry remains in the first unprotected group. All other suffix groups consist entirely of new births. This reduces the exceptional even-P tests in the next sandwich to exact ancestry-interval lengths (and, for magnitude, the corresponding lifetime-mass differences). It does not prove that the required parity guard is always met.

## 4. One more scalar step gives the next sandwich near list

Let N have width n at the end of the huge far sweep. Apply one further gadgetScalar arithmetic step, calling its symbolic output N^+ of width m+1, where m is the number of positive residual rows in the short drain. The next double-bridge crossing has leaders and marked near list exactly

    a'=2^(m+1)+1,
    b'=2^(n+1)+2^m,
    p'_j=q^+_(j+1),
    q'_j=p^+_j,       j=0,...,m-1.

Proof: the short drain has leaders 2^(n+1)-1 and 2^(n+1)-1 before trailing ghost merging. Its clear positive rows have residual p_(i_j)-2^(i_j+1)+1 and aggregated Qbar_j. The odd E crossing makes m inner marked rows whose p are Qbar_(j+1) (or bbar at the final row), and q are those positive residuals minus one. Its new leaders are 1,2^(n+1). The strict inner drain subtracts 2^(j+1)-1 from P and adds 2^j to Q; the double bridge subtracts one more P and marks every row. The displayed p'_j equals the next scalar step's q^+_(j+1), including its last birth q^+_m; q'_j equals its p^+_j. The inner drain's leaders are 2^(m+1)-1 and 2^(n+1)+2^m-1, and the double bridge adds 2 and 1, respectively. All conclusions apply under the existing short-Q and double-bridge guards.

This expresses the symbolic near list of the next sandwich entirely in terms of consecutive lifetime/ancestry snapshots, without constructing its intermediate short drain or the huge inner word.

## 5. Reproduction

Run `node gadget_credit.js` in this directory. The deterministic independent credit/ancestry arithmetic test covers 24 synthetic protected prefixes, 3,072 gadget rounds, 71,491 current ancestry groups, and five full post-sweep sandwich projections compared against afterSweepTail. All passed. These tests are checks of exact identities, not the proof by induction and not a computation of the authentic astronomical configuration.

The remaining hard problem is a compressed lifetime/ancestry oracle at time 2^57 (even for the constructed case) or the still-larger authentic horizon. The existing lifeIter formalization and event-driven evaluator FastLifetime.md can now be reused rather than constructing a new paired evaluator. Width grows rapidly in ordinary replay; the symbolic reduction does not pretend otherwise. No F421 decision or BB(6) value is implied.

## 6. A one-shot sufficient guard for the next sandwich's first sweep

Let a new sandwich have near width n, odd leader a>=1, b>=3*2^n, middle width f>=2 and K=2^f-1; assume the middle and separator budgets in SandwichRecurrence. A sufficient condition for its entire initial restore and first K-round sweep is:

    q_i>=2^i+1 for every initial near row;
    p_i>=1 for every row;
    p_i>=(3K+3)*2^i for i=0 and every even-P row.

Proof: protect row zero and all even-P rows. In the first marked drain the visit cap v at old rank i is at most 2^(i+1)-1. A protected row has positive residual >=2; an unprotected row has odd P, so either deletes legally or has positive even residual >=2. If a surviving row compresses from old rank i to j, the incoming carry clock is at least 2^j-1 (each earlier survivor doubles the clock plus one, and deletion never decreases it), so its Q increases by at least 2^j. Its clear Q is therefore at least 2^i+1+2^j. This proves the strict swapped drain's Q and P budgets: each nonterminal next clear row has Q>=2^(j+1), the final leading Q is at least the initial b, and every surviving clear P>=2. The restoration formula subtracts 2^j from the clear Q, so the restored row still has Q>=2^j+1. A protected row's restored P is at least

    (3K+3)*2^i - (2^(i+1)-1) + 2^j - 1
      >= (3K+2)*2^j.

An unprotected surviving row has j>=1 since row zero survives, and its restored P is odd (odd initial P minus odd visits plus 2^j-1). The new birth P is odd since a is odd and its scale L>=2; its Q>=b-L>=2L>=L+1. Thus the restored list meets the protected first-sweep invariant proved in SandwichRecurrence §3 for K rounds. No initial restore or first-sweep events need to be enumerated.

For the projected next sandwich in §4, n=m, its leaders automatically meet the conditions: old gadget width >=m, so b'=2^(old width+1)+2^m>=3*2^m; a' is odd. Its initial Q rows are p^+_i; every normalized suffix row at i>=2 has p^+_i>=2^(i+1)-1>=2^i+1. Its initial P rows are q^+_(i+1). For new-only ancestry groups of positive rank these P are odd exactly for odd ancestry counts. Even groups with at least one ancestor born when the old total near width was >=i+1+f are automatically protected, because that single credit gives

    P >= 2^(i+f+2)-1-2^(i+1)
      >= (3K+3)*2^i   (f>=2).

Consequently only the initial/protected-prefix exceptional groups and even-ancestry groups whose maximum ancestral old birth width is less than i+1+f require additional magnitude tests. This is a sufficient localization, not a claim that the exceptional groups satisfy the bound.

For the constructed nested case, the first nine projected rows are completely explicit without any lifetime oracle: P=q_(i+1)(0), Q=p_i(0)-2^57*2^i. All nine satisfy the new sufficient guard (only row zero is protected). All normalized suffix Q satisfy it automatically; the row at index 9 involves the single initial suffix ancestor, which always stays in the first unprotected group (rank 10). Its permanent credit is 2^68-513; adding any other credits only increases it. Therefore P_9>=2^68-1537=295147905179352824319 > 3*2^66=(3K+3)*2^9, independently of its parity. Its Q is the affine protected p_9(0)-2^57*2^9, also meeting the required budget. Thus all ten initial-prefix-derived rows pass. Beyond them only low-birth-width-gap even-ancestry groups need a P test. Thus the enormous next first sweep has been reduced to a specific ancestry/width predicate, rather than a raw paired-coordinate evolution. The second sweep still has its own near guard.

### Small power-of-two diagnostic: the sufficient condition is not universal

For the normalized seed [1], d=10, initial credit 2^68-513, evolve lifetimes and additive group credits for t=2^k. For each new-only group at local suffix rank j (global rank d+j), test its even Q against the proposed next-sandwich P bound 3t*2^(d+j-1). The exact failing-group counts for t=2,4,8,16,32,64,128,256,512,1024,2048,4096 are respectively

    0,1,0,0,1,0,1,6,0,5,6,13.

This is only a counterexample to the **sufficient magnitude guard**, not a source obstruction. Some failures are within a few positional units of the conservative bound, while others are substantially below it. Therefore do not seek a universal all-power-of-two version of that simple guard; either certify the specific huge horizon or use finer protected/drain bounds and nested recovery.

Reproduce the diagnostic with `node gadget_credit.js diagnostic 4096`.

A slightly sharper sufficient magnitude bound is available without changing the recurrence. In the first-sweep induction with k remaining rounds, use protected P >= (3k+1)s+1 rather than (3k+2)s. For k>=1, the first residual is at least 2s+2, so the intervening decrement and the second drain leave residual >=2. With final compressed scale u<=s, the restored P is >=(3k-3)s+u+1 >= (3(k-1)+1)u+1. All Q and unprotected-row arguments are unchanged. The initial restoration then only needs protected P >= (3K+2)s+1. This small improvement may remove borderline magnitude tests, but does not eliminate the genuinely small low-gap even groups in the diagnostic.
