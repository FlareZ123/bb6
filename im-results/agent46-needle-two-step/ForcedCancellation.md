# History-forced prime powers in exact terminal cancellations

Agent 46, 2026-12-01. Paper-level arithmetic theorem using the source-accepted affine terminal inverse correspondence (Agent20, run 46220498664). No all-time Space Needle decision, canonical Cover, or new exact BB(6) value.

## General theorem at any reverse depth

Use shifted counter b, positive odd L, even d and n>0 with 2Lb=2^n+d. The inverse history has denominator L equal to the product of all D_j=2^j+3 for prior positive denominator indices j. The invariant d<2L is preserved by each legal inverse step. The next index m has C=d+L(5-2m). The accepted two-term cutoff says that outside its ordinary range, D_m divides 2^n+C only if m divides n and C=-(-3)^(n/m). For m>=4, C<0, so k=n/m is positive even and 3^k=2Lm-d-5L.

For any prior index j let t=ord_{D_j}(2). Since D_j divides L, reduction of the affine equation and C gives

    2^n = -d = 3^k = 2^(jk) (mod D_j),
    hence t | k(m-j).

For every odd prime p != 3 and e>=1 with p^e | t, put R_j=L(2j-5)-d. If p^e does not divide k, then p divides m-j, giving 3^k = R_j (mod p). But positive even k implies 3^k is a nonzero square mod p. Thus

    R_j^((p-1)/2) != 1 (mod p)  =>  p^e | k.

This uses Euler's criterion only on a prime p, including the zero-residue rejection. More generally for every modulus h dividing t/gcd(t,k), the necessary congruence is 3^k = R_j (mod h). Unlike a modular test on ordinary m, these are forced factors of the *small cancellation exponent* k from arbitrary previous history, independent of the giant candidate denominator 2^m+3. This sharpens the existing unique-exception method; no claim that the ordinary range disappears.

## Exact second-edge classification

For first index j from terminal 2^(N-1), the affine node has n=N+j, L=D_j, d=2^j(5-2j). Set B_j=d+5L=2^j(10-2j)+15. Any second exact cancellation at m>=4 is described by

    k>0 even, m=(3^k+B_j)/(2L), N=km-j.

For a fixed j this is an integer parameterization, not a scan of N. The forced residue is R_j=(2j-5)(2^(j+1)+3). For completeness the two legal edges exist iff m is an integer >=4, N>=2, the positive cofactor G_k(2^m,-3)/L is an odd integer >=3, and the first cofactor (2^N+5-2j)/L is >=3. Here G_k(X,Y)=sum_{i=0}^{k-1} X^(k-1-i)Y^i. Indeed (2^m+3)G_k=2^(km)-3^k. Full L-divisibility of G_k implies first-edge integrality because 2^(km)-3^k=2^j(2^N+5-2j)+L(5-2m), with 2^j a unit mod L. The second exact quotient is then G_k/L. Both oddness conditions are automatic when integral. Do not substitute D_m-divisibility alone for full L D_m-divisibility.

The finite congruence decision for fixed j is constructive. Enumerate k=2h in the cyclic orbit of 9 mod L; 9^h must equal -B_j. Then apply the forced factors. For an exact remaining class, let t=ord_L(2). The value of m mod t is determined by 3^k mod 2Lt, once integrality holds (parity is automatic). G_k mod L is a matrix entry of [[2^m,1],[0,-3]]^k. Both diagonal entries have orders dividing t, so the matrix to power t is unipotent and its power Lt is identity modulo L. Consequently k mod Lt and 3^k mod 2Lt suffice for the modular part of the full two-edge test. The powers of 3 modulo 2Lt are eventually periodic, with the finite 3-primary preperiod handled separately. Positivity and m>=4 are checked separately; no unjustified cancellation of a common denominator factor is made.

## Complete uniform second-exception exclusion for j=1..20

The exact cyclic enumeration (script below) finds only three j with any residue h satisfying 9^h=-B_j mod L:

| j | L | order of 9 | h residue | order of 2 |
|---:|---:|---:|---:|---:|
|1|5|2|1|4|
|9|515|34|6|204|
|18|262147|43691|30297|262146|

All other 17 j are ruled out for every k (not a bounded k sample). For j=1, k=2 mod4, and m=(3^k+31)/10 is divisible by 4, since 3^k=9 mod40. Hence N+1=km is divisible by 4, whereas first-edge integrality requires 2^N=2 mod5, or N=1 mod4. Contradiction.

For j=9, k=12 mod68, hence 17 does not divide k. But 17 divides t=204, and R_9=6 mod17 is a quadratic nonresidue. The forced-factor theorem requires 17|k. Contradiction.

For j=18, k=60594 mod87382, hence 43691 does not divide k. The prime 43691 divides t=262146, and R_18=-31 mod43691. Exact modular exponentiation gives (-31)^21845=-1 mod43691, so the forced-factor theorem requires 43691|k. Contradiction. The script establishes primality by trial division and checks multiplicative orders by factor reduction. These are exact finite arithmetic certificates for infinite parameter families. No Lean compilation claimed; local execution infrastructure returned ClientError, so the exact arithmetic was executed through JS BigInt.

This eliminates every second exact cancellation with m>=4 following an initial terminal predecessor index j<=20, for every terminal exponent. It does not exclude regular (small) second predecessors, the first cancellation itself, larger j, or all-time blank reachability.

## Next cancellation terminal r=15: exact prefix evidence

N_0=9^15=205891132094649, a=(N_0+5)/2=102945566047327, N=30a=3088366981419810. Terminal T=2^(N-1) has its known large predecessor m=a. Exact BigInt modular tests for m=1..5000 find precisely one additional ordinary predecessor, m=3; the large feeder F=AP/2 (A=2^a, (A+3)P=A^30-N_0) has no parents in that interval.

The additional node B=4(2^N-1)/11 has affine representation 22B=2^(N+3)-8. Its full inverse test is 11(2^m+3) | 2^(N+3)+47-22m, with positive odd quotient. The exact prefix m=1..10000 has no parents. Its large exact cancellation is impossible by the j=3 theorem above (also n=N+3 odd). All tested positive quotients are far above 3 by the exponent gap; AP>2^(N-2) follows from A>3 and N_0<2^(N-1). Remaining ordinary ranges are not checked. Do not count r15 as excluded.

Reproduce with Node.js: `node forced-cancellation.js`. It enumerates complete cyclic orbits for j=1..20 and computes the finite modular prefix without constructing any of the giant counters. Output is recorded in forced-cancellation.json. Next use the forced-order test on remaining large affine exceptions and integrate generalized exact scanning for ordinary indices; do not rerun r14.
