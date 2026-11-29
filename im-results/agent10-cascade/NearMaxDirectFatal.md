# #746: complete direct-fatal exclusion for all near-maximal valuations with gap <=12

**Status:** paper argument with external Matveev bound and exact, independently reproducible BigInt interval arithmetic; not a Lean theorem. For every odd reset at source level k whose valuation t satisfies 0<=k-t<=12, the direct fatal equation has precisely two valid prepared-state solutions:

| k | t | d | fatal child level L |
|---:|---:|---:|---:|
| 2 | 1 | 13 | 4 |
| 3 | 1 | 27 | 5 |

In particular no direct fatal output is possible at any source level k>=4 in this whole valuation band, regardless of the blank-root history. This does **not** exclude final-even fatality, smaller valuations, or settle #746. The original-source fatal cutoff 50,000 is unchanged. This applies to the exact literal `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`.

This extends the descaling parameterization in [ADJACENT-EVEN-FATAL-ODDPART.md](ADJACENT-EVEN-FATAL-ODDPART.md). The new argument is an all-index proof, not a finite scan of source levels. It also follows the logarithmic-form approach in [ResonanceStreakLogarithmicBound.md](ResonanceStreakLogarithmicBound.md).

## 1. Exact reduction and an effective finite exponent bound

At any genuine odd reset, the source parameter is P=2^t d, d positive odd, and

    6*2^k+1 <= P <= 8*2^k-1.

The interval lies strictly between two consecutive multiples of 2^(k+1), so t<=k. For g=k-t, this is equivalent to

    6*2^g+1 <= d <= 8*2^g-1.

For g=0,...,12 there are exactly 8191 distinct odd d, all less than 2^15. The direct fatal condition is

    d*3^T = 2^N-(2N-3),    T=t+1, N=L+3.             (1)

Here T>=1, N>=3 and k<L. In particular T<N. The quantity Lambda=d*3^T*2^(-N)-1 is nonzero with |Lambda|=(2N-3)/2^N.

Apply Matveev's real logarithmic-form lower bound over Q to the three positive rational bases d,3,2 and exponents 1,T,-N. In the usual product-minus-one formulation (see Theorem 2.1 in [J. Number Theory, DOI 10.1016/j.jnt.2020.05.005](https://doi.org/10.1016/j.jnt.2020.05.005), citing E. M. Matveev, Izv. Math. 64 (2000), 1217–1269), it gives

    log|Lambda| > -1.4*30^6*3^4.5*(1+log N)*log d*log 3*log 2.

No multiplicative independence assumption is needed for this nonzero product. For N>=16, 2N-3<=2^(N/2), so comparison yields

    N < 2*1.4*30^6*3^4.5*log d*log 3*(1+log N)
      < 3.63*10^12*(1+log N).

Here 1.4*30^6*3^4.5<1.5*10^11, log d<11, log 3<1.1. The function N/(1+log N) increases for N>1, and 1+log(10^16)<38. Consequently every solution, including N<16, satisfies N<M=10^16 and T<M. This bound alone is too large to enumerate.

## 2. Exact interval certificate reduces N below 100

Set alpha=log2(3), beta=log2(d). Equation (1) and -log(1-y)<=2y for 0<y<1/2 imply for N>=16

    0 < |T*alpha + beta - N| < 8N*2^(-N).          (2)

For any positive integer q and integer p,

    ||q*beta|| <= q*|T*alpha+beta-N| + T*|q*alpha-p|,

where ||.|| denotes distance to the nearest integer. Thus a certified positive value

    eps = ||q*beta|| - M*|q*alpha-p|

gives eps < 8Nq*2^(-N). The exact-integer companion script [near_max_direct_fatal.mjs](near_max_direct_fatal.mjs) verifies, for **every** non-power-of-three d in the 13 bands, eps>10^(-6) for at least one of the following fixed pairs (p,q):

    206745572560704147 / 130441933147714940
    423372672964960618 / 267118416222671843
    630118245525664765 / 397560349370386783
    6724555128221608268 / 4242721909926539673

The verification uses no floating-point logarithms. With S=10^100, for 1<=a/b<=2 use z=(a-b)/(a+b) and the positive series

    log(a/b)=2*sum_(i>=0) z^(2i+1)/(2i+1).

Each scaled power is computed by downward-rounded exact integer recurrence. Because z^2<=1/9, its error is <9/8 units at every step; rounding each divided term loses <1 additional unit. For 120 terms the total scaled error of the doubled sum is <720; the omitted tail is <3*S/3^241<1. Hence the integer interval [sum,sum+1000] is sound. For arbitrary d write d=2^e*(d/2^e), and divide the positive interval for log(d/2^e) by the one for log 2 using downward/upward rounding. The resulting interval bounds S*log2(d). The distance-to-integer lower bound is the smaller endpoint distance to the enclosing integer boundaries, or zero if the interval crosses one. The upper bound for |q*alpha-p| is the maximum absolute endpoint difference. Every certificate inequality is a BigInt comparison.

The powers of three are d=27,243,6561. For d=3^j, beta=j*alpha; instead of eps use the first pair, whose gcd is 1, q>M+20, and (M+20)*|q*alpha-p|<1/2. Since 0<T+j<q, the nonzero integer (T+j)*p-N*q has magnitude at least 1. Therefore

    q*|(T+j)*alpha-N| >= 1-(T+j)*|q*alpha-p| > 1/2.

This also gives eps>10^(-6) in (2). All four q are less than 5*10^18, and

    8*100*(5*10^18)*10^6 < 2^100.

Since N/2^N decreases for N>=2, inequality (2) is impossible for N>=100. Thus **all possible solutions satisfy N<100**, including the originally omitted N<16.

## 3. Complete small-exponent check

For each 3<=N<100, let X=2^N-(2N-3). Divide X successively by 3 as long as the division is exact. Each quotient d corresponds to exactly one T>=1. Check every g=0,...,12 for the source band and k=T-1+g<L=N-3. This covers all solutions of (1) satisfying the exact source band and child level. The two rows in the opening table are the complete output. For each, the prepared source height h=2^(t+1)d-8*2^k-k-5 lies in the source level band, so these are genuine local odd reset solutions, not spurious arithmetic candidates.

The tool-runtime execution of the BigInt certificate checked 8191 odd d: three powers of 3 and 8188 others. First successful pair counts for the latter were 7728,441,15,4. All had eps>10^(-6). The exact finite solution check agrees with the two displayed rows. The script contains assertions for all of these counts and the cutoff, and can be run with Node.js without packages or external data.

## 4. Limits and next task

The method can be extended to larger bounded gaps g by enlarging the finite d roster and using further certified approximants if required. Merely extending the constant 12 repeatedly is not the highest-value next step. The final-even equation has an additional unbounded power-of-two term times the linear level offset; its required valuation control is the genuinely harder problem. See [ResonanceStreakLogarithmicBound.md](ResonanceStreakLogarithmicBound.md) for the asymptotic two-regime argument using Yu and Matveev. Neither this direct-only result nor that asymptotic result constitutes a complete blank-root certificate.
