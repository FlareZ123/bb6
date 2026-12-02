# Counter collision and a complete two-clean-counter prefix classification

Paper-level mathematics for all nine alternating-gap machines; no authentic-root verdict. This refines [BorrowedCounters.md](BorrowedCounters.md), rather than extending a finite root replay.

## 1. Synchronized active stack

Let

    A_d(n;m_1,...,m_d;U) = 3^n 20 3^m_1 20 3^m_2 ... 20 3^m_d U.

Assume that the first r returns of U are all odd, with U_j=S^j(U) and leading-3 lengths ell_j. Require the signed borrowing inequalities on the deepest counter:

    m_d - 3j + ell_j >= 1   (0 <= j < r)
    m_d - 3r + ell_r >= 0.

For 1 <= i < d require m_i >= 9*5^(d-i-1)*r. Then the first 5^d*r returns of A_d are odd and have endpoint

    A_d(n + 6*5^(d-1)*r;
        m_1-9*5^(d-2)*r,...,m_(d-1)-9*r;
        shift_(m_d-3*r)(U_r)),

where the last displayed item means the entire suffix following the last 20, not a separate counter. For d=1 this is the signed lifting lemma itself. All F0 gates are precisely those in the r suffix returns.

Proof: after j completed five-blocks of a child active wrapper, its leading length is 6j; at the intermediate t=5j+e (0<=e<=4) it is 6j+e, provided the child's complete five-block is legal. Hence its parent deficit before the last executed child step t=5R-1 is 9R, and the endpoint deficit is also 9R. All previous deficits are smaller. Thus 9R exactly suffices to lift a child's R complete five-blocks. Induct on the number of active wrappers. The cost of this synchronized jump is the base r-return cost plus

    sum_{i=1}^d [R_i(50*n_i+10*m_i+254)+135*R_i*(R_i-1)],
    R_i=5^(d-i)*r, n_1=n, n_i=0 for i>1.

This gives a direct arithmetic deadline for each active wrapper rather than a sequential subtraction of homogeneous runs. In particular a pair of active wrappers can advance 25*r returns and consume exactly 9*r outer-counter units and a signed 3*r inner units. The next local collision is a residue event, not an unrestricted new word.

## 2. Nine active-pair collision residues

For arbitrary n>=0, x>=2, suffix U, and a=0,...,8, the input

    3^n 20 3^a 20 3^x U

has the following **prefix-autonomous** trace. Each row makes the indicated number of successful canonical returns, no F0 or F1, without reading any gap of U. The table gives n=0, and x is variable. For n>0 prepend 3^n to the output if it is odd; insert 3^n immediately after the initial 20 if it is even. Add 10*n per return to cost. Every output preceding the listed endpoint is odd.

| a | returns | endpoint at n=0 | successful cost | final parity |
|---:|---:|---|---:|---|
|0|4|3^5 20 3^(x-1) U|204|odd|
|1|6|20 3^8 20 3^(x-2) U|410|even|
|2|8|3^9 212 3^(x-1) U|628|odd|
|3|10|3^13 1 3^(x-1) U|922|odd|
|4|14|20 3^17 20 3^(x-2) U|1638|even|
|5|16|3^(x+19) U|2066|odd|
|6|19|20 3^22 20 2 3^(x-2) U|2827|even|
|7|18|3^21 200 200 3^(x-1) U|2592|odd|
|8|18|3^21 200 3 200 3^(x-1) U|2622|odd|

Verification is a fixed finite prefix calculation on the input 20 3^a 20 33 followed by an opaque suffix; every step uses the common scan/decoder and stops before the suffix. This proves the full arbitrary-x row by taking the opaque suffix to be 3^(x-2)U. [prefix-affine.js](prefix-affine.js) checks the finite traces; [prefix-affine-certificate.json](prefix-affine-certificate.json) gives their endpoints and counts. This is a finite exhaustive derivation from the established canonical laws, not an extrapolation from large simulated counters.

Some useful consequences: row 2 subsequently transmits S(U) through the continuation 212, preserving its parity and all gates, with live cost surcharge 10x+104 for the extra step (halt surcharge 4x+44). Row 3 reaches a known F0 with second gap 3. Row 5 removes both active wrappers without reading U. The remaining rows separate into even resets or short continuation prefixes. Thus when the outer 9-unit deadline expires with at least two gap-3 symbols at the inner counter, there is always a certified finite safe transfer; a new local halt requires further dynamics, not the mere exhaustion of the outer counter.

## 3. Exact classification of two-clean-counter autonomous halts

For arbitrary nonnegative m,x, consider the prefix

    E_2(m,x;W) = 20 3^m 4 3^x 4 W,

where W is completely opaque. Stop the common canonical computation at the first variant-specific F0 query, the first F1 query, or the first need to inspect a gap of W (including whether W is empty). Then the first stopping event is F1 **if and only if (m,x)=(12,2)**. In that case the 35 successful canonical returns and final query cost 8938 successful primitive transitions, as proved in BorrowedCounters.md. The theorem does not classify behavior after a boundary or F0, and does not claim that every prepared word outside (12,2) is nonhalting.

Proof for unbounded m. Put V=4 3^x 4 W. Its prefix-autonomous odd sequence before the first boundary has length r=5 (x=0), r=6 (x=1), or r=9 (x>=2). There are no gates or even outputs. The corresponding maximal signed deficit D=max_{0<=j<=r}(3j+1-ell_j) is 11,11,18, respectively. These are finite common traces, with x>=4 handled in a single affine branch and x=2,3 checked separately. For m>=D the signed lifting lemma lifts all r known odd returns and then three further odd countdowns. The next return scans through the 200 continuation to the same opaque boundary. No F1 or F0 was encountered. In particular m>=18 needs no enumeration.

Proof for remaining m=0..17. The affine prefix checker symbolically represents each run length as c+d*t with t>=0. A positivity branch is permitted only for c>0,d>=0 or c=d=0, and a parity branch only for even d. Consequently a passing trace is valid at every t>=0, not just at its constant term. The checker uses only the common no-F0 scan/decoder, treats any necessary peek at an absent prefix symbol as opaque-boundary, and copies the unread known prefix in front of the same W. Its cases are x=0,1,2,3,4,5 and x=6+t. All 18*7 cases reach a first stopping event in at most 62 successful canonical returns; there is exactly one F1, at m=12,x=2. The complete finite certificate is the JSON file. For x>=6 the affine branch guards are all satisfied. This and the preceding unbounded-m argument cover every natural m,x, with no numerical cutoff on either parameter. If a leading 3^n is added, the prefix law preserves every stopping class and adds 354n to the halting cost.

The bound m>=18 is deliberately the correct signed threshold, including the final before-query deficit; m=17 is enumerated. The first implementation attempt flagged that endpoint threshold and was corrected before the committed certificate.

## 4. Consequences and limits

The pair table and uniqueness theorem isolate the collision logic that a future inductive invariant must handle. The explicit two-clean-counter bad prefix is genuinely isolated in the pre-boundary, pre-F0 sense; longer clean prefixes can contain its lifted cylinders. The next goal is an inductive language or a higher-level arithmetic invariant for the actual blank-root orbit. It is not enough to observe that the authentic finite trace has not encountered (12,2).

The code is a finite, independently inspectable certificate at the canonical-map level. It has not been kernel-checked in Lean and does not discharge any global Cover. Local shell remains unavailable. Reproduce the certificate with `node prefix-affine.js`.
