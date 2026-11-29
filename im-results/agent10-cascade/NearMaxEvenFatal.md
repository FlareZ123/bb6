# Near-maximal odd valuations: the final-even fatal branch

**Status:** paper proof using published real and p-adic logarithmic-form bounds, plus an exact integer finite certificate. Not Lean-formalized; prepared configurations, not a reachability proof from the blank tape.

This completes the complementary fatal route to [NearMaxDirectFatal.md](NearMaxDirectFatal.md). For every source level k, write t for the valuation of the odd exit parameter and g=k-t. For 0<=g<=12, the only final-even fatal candidates are

| k | t | g | d | odd child level L | w |
|---:|---:|---:|---:|---:|---:|
|3|0|3|55|4|3|
|8|0|8|1757|9|7|
|8|1|7|831|9|5|
|9|1|8|1801|10|3|

In combination with the two direct-fatal cases in the companion result, **no odd exit of source level k>=10 with g<=12 can be the last odd exit before fatality**, even when arbitrarily many same-level even resets are allowed afterward. The statement uses the established no-two-consecutive-even-level-exits source theorem. It does not exclude fatality after further odd exits or prove the actual root orbit nonhalting.

## Exact reduction

Use the cascade coordinates from the directory dossier. The genuine odd parameter is P=2^t d, where d is odd and
`6*2^g+1 <= d <= 8*2^g-1`, g=k-t>=0. Its child coordinate is x=d*3^T, T=t+1. For a final adjacent even fatal exit from child level L, let N=L+4 and v=2L+5=2N-3. The necessary equation and bands are

```
d*3^T + (2^w-1)*v = 2^N,  w>=2,
2^(N-1)-(2L+3) <= x < 2^N-v,
k=T-1+g < L.
```

These are precisely the F2 constraints in the signed-dyadic dossier. In particular T<N, d<32768, and for L>=2, x>=2^(N-2). Reduction mod 3 gives 3∤v (and w odd), since x is a multiple of 3. The equation also gives 2^w v=2^N+v-x<2^N for N>=6, so w<N and w=v2(x-v).

## 1. Explicit p-adic upper bound

Use Bugeaud–Laurent, Corollary 1, as stated in [Lemma 2.6 of *On a problem of Pillai involving S-units and Lucas numbers*](https://doi.org/10.1007/s10998-025-00649-x). For two multiplicatively independent rational 2-adic units a,b, with positive exponents T,1, choose heights H1>=max(h(a),ln 2), H2>=max(h(b),ln 2). Their bound is

```
v2(a^T*b-1) <= 48/(ln 2)^4 * H1*H2 *
  max{ ln(T/H2+1/H1)+ln ln 2+0.4, 10, 10 ln 2 }^2.
```

Here the local degree and the residue-order parameter both equal 1. Take a=3,b=d/v. Dependence would imply d/v=3^j for an integer j; because 3∤v this forces v=d/3^v3(d)<=32767, so N<=16385. Thus for N>=16386 the units are independent. Choose H1=1.1,H2=ln(2N), and use T<N, ln ln 2+0.4<0.1, and H1,H2>1. The maximum is <=ln N+1 (also >10). Since 48*1.1/(ln 2)^4<240,

```
w <= 240 ln(2N)(ln N+1)^2.                    (A)
```

The rational valuation equals v2(x-v) because v is odd. This estimate has no unknown constants.

## 2. Reduce N to less than 10^16

Apply the same Matveev form and constants as in NearMaxDirectFatal.md, to the nonzero form x/2^N-1=-(2^w-1)v/2^N. This gives

```
N-w < 2*10^12(1+ln N)+log2(v).                 (B)
```

If N>=10^16, the right side of (A) plus the right side of (B) is <N: at 10^16 use ln N<37, ln(2N)<38, log2(v)<60, giving a sum <8*10^13; after division by N all summands decrease for N>=10^16 by differentiation. Contradiction. The dependent case is already below this bound.

## 3. Real approximation forces w close to N

The exact interval certificate in near_max_direct_fatal.mjs proves, uniformly for the entire d roster, 1<=T<10^16, and all integer N, that

```
|T*log2(3)+log2(d)-N| > 10^-6/(5*10^18).
```

This uses the same inhomogeneous continued-fraction inequalities independent of the direct-fatal equation; the powers of 3 are covered by its homogeneous inequality. Set y=(2^w-1)v/2^N. For N>=6 the child band gives 0<y<3/4. Since -log2(1-y)<8y (integrate 1/((1-y)ln 2) on [0,y]),

```
2^(N-w) < 8 * 5*10^18 * v * 10^6
         < 8 * 5*10^18 * 2*10^16 * 10^6 < 2^140.
```

Hence N-w<140. Combining with (A) rules out N>=2,000,000: at that endpoint ln N<15, ln(2N)<16, so the bound on w is <983040, whereas N-140=1999860. The ratios (ln(2N)(ln N+1)^2)/N and 140/N decrease thereafter. All possible N therefore lie below 2,000,000. For N>=200, w>=61, so in particular

```
d*3^T == 2N-3 (mod 2^60).                     (C)
```

## 4. Exact finite certificate, all 8191 coefficients simultaneously

Run `node near_max_direct_fatal.mjs && node near_max_even_fatal.mjs` in this directory.

Let alpha=log2 3, F=2^40. The positive rational-series interval computation in the latter certifies

```
1+643173071355/F <= alpha <= 1+643173071356/F.
```

For T<2,000,000 the interval length after multiplication by T is <1. Maintaining the lower fixed-point accumulator gives b=floor(T*(1+643173071355/F)); floor(T*alpha) is b or b+1. From 2^(N-2)<=x<2^N and 7<=d<2^15, every candidate N lies in [b+3,b+18]. All arithmetic in the accumulator is exact binary64 integer arithmetic (<2^53).

Maintain r=3^(-T) modulo 2^32, using multiplication by 2863311531 modulo 2^32. For each of the 16 possible N, condition (C) implies the unique candidate

```
d = (2N-3)*r mod 2^32
```

because d<32768. The candidate is tested against the exact d roster and k<L, then tested modulo 2^60 by BigInt repeated squaring. For 200<=N<2,000,000 the certificate reports **88** survivors of the 32-bit filter and **zero** of the 60-bit filter. This is not a heuristic search: it includes every possible exponent T<N, all d, all child levels, and all w through a necessary congruence.

For N<200 the certificate enumerates T<200 and all 8191 d, directly computes x, checks child band and k<L, and checks that (2^N+v-x)/v is an integer power of two >=4. The four rows above are exactly the output. For L=1 the same small search covers N=5; no such row survives.

## Consequence and limitations

Together with the companion direct-fatal result, every last odd exit of a fatal prepared trajectory at k>=10 must have g>=13, i.e. t<=k-13. The result does not restrict a high valuation earlier in the orbit, and cannot on its own exclude a fatal trajectory at a general gap. It improves the all-index classification, not the blank-root numerical cutoff. The analytic theorems are external dependencies; the exact finite certificates have been executed in the JavaScript tool runtime, not in Lean. No claim of source-native formal verification is made.
