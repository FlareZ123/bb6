# Affine-offset producer rays: a periodic-resonance criterion

This is a paper theorem extending RationalTargetRays.md. It concerns the exact dangerous family 7A+42k+58=B=2^(24k+25), and non-Equal producer states (A,D) in the guarded strip A+1<=D<=3A+1 with authentic Phase6. Fix positive integers q,r, and integers b1,b0, with

    q D = r A + b1 k + b0.

Unlike fixed offsets, affine offsets can create local inverse trajectories of arbitrarily large depth. The following criterion identifies the only possible obstruction to density-zero counting for an individual fixed affine ray.

## 1. Coefficient-controlled binary prefix

Set a=6r-b1, d=6(q+r)-b1=a+6q. The crossing-word identity in RationalTargetRays.md now yields the necessary congruence

    7(a+dQ) k + T0 = 0 mod 2^(L+1),
    T0=58r-7b0-21q+Q(23q+58r-7b0)+7qJ.

Here Q is the binary low-to-high code H=0,F=11, and J is the same rank-offset sum. If feasible words have a uniform bound on v2(a+dQ), then the number of authentic producer parameters k<=K is O(K^alpha+log K), with constant depending on the ray, by the same Fibonacci count and L choice. A zero coefficient is assigned infinite valuation.

If d=0 then a=-6q is nonzero, so the bound is immediate. Otherwise divide a,d by their common power of 2, say 2^g, and call the results a',d'. If d' is even then a' is odd and the valuation is exactly g. In the remaining case d' is odd. The condition v2(a+dQ)>=g+j means that the first j bits of Q agree with the unique 2-adic expansion of -a'/d'.

This rational expansion is effectively eventually periodic: normalize denominator positive, start numerator n=-a', and at each bit let epsilon=n mod 2 and replace n by (n-epsilon*d')/2. The integers eventually enter [-d',0], a finite forward-invariant interval, and repeat. If any completed run of ones in the infinite expansion is odd, there is a finite forbidden prefix. Every legal padded word avoids that prefix, giving a uniform valuation bound. Otherwise the expansion parses as H=0,F=11 forever, including the all-ones tail case. It then has a preperiod and repeating nonempty legal H/F word: choose a cut at a letter boundary, and double the bit period if necessary to preserve the pairing of ones. This decomposition is constructive.

## 2. Virtual affine intercept and periodic drift

For a producer on the affine ray put U=A+2,V=D+3 and write

    7q U = q B - x(k),
    7q V = r B - y(k),
    x(k)=q(42k+44),
    y(k)=(42r-7b1)k+58r-7b0-21q.

The homogeneous coefficients of B evolve under the source inverse maps; at a prefix of weight p their denominators divide 2^p. The virtual coordinates evolve by

    H: x'=x+y/2+7q, y'=y/2;
    F: x'=x/4, y'=y+3x/4+42q.

In particular N=x+y increases by 7q per H and 42q per F. At all prefixes of a genuine crossing word (p<=L+1<=24k+19), the homogeneous B contributions are integers. Therefore the scaled virtual x(k),y(k) must be integers. We use this as a necessary condition; we do not assume q odd or virtual positivity.

Along the infinite coefficient-controlled code, at each complete prefix of weight p we have a+dQ=0 mod 2^p (indeed modulo 2^(p+g)). Thus the k-coefficient of the virtual y after this prefix, 7(a+dQ)/2^p, is an integer; so is the k-coefficient of x since the sum coefficient is unchanged. Consequently any nonintegral virtual intercept encountered on this infinite code rules out all authentic producer words agreeing through that prefix. This again gives a finite uniform valuation bound for feasible crossing words, except for words whose padded length is shorter than the prefix. Those shorter words cannot appear at unbounded L, and can be discarded as O(1) small k by taking L growing with K.

For the eventually periodic case compute the virtual intercept after the preperiod at k=0, denoting its coordinates by N0,y0. For the period let t be its weight, P=2^t, Q,J its code and rank-offset sum (resetting the period rank to zero), and S its rank cost (H=1,F=6). The intercept trajectory at period boundaries satisfies exactly

    N_i=N0+i D0, D0=7qS,
    y_(i+1)=(y_i+Q N_i+7qJ)/P.

Set

    u=Q/(P-1),
    v=(7qJ-P*u*D0)/(P-1),
    e=y0-u*N0-v.

Solving the affine recurrence gives

    y_i=u*(N0+i D0)+v+e/P^i.

The first two terms have a fixed rational denominator M independent of i. If e is nonzero, for all sufficiently large i we have 0<|e|/P^i<1/M. Then y_i is not an integer (whether or not the first two terms form an integer). Such an i is effectively computable from the rational data. If e=0 but u D0 is not an integer, two consecutive y_i cannot both be integers. The same consideration applies at intermediate letter positions: each virtual coordinate is then affine in i with rational intercept and drift, so integrality for every i is equivalent to integer intercept and integer drift at every intermediate position.

**Dichotomy.** For a fixed affine ray, either a finite prefix yields a uniform valuation bound on all sufficiently deep feasible words (and density-zero authentic producer parameters), or its coefficient-controlled infinite code is eventually periodic with exact intercept resonance e=0 and integral virtual drift and intercept at every letter position. The criterion is decidable with finite rational arithmetic. Resonance is only an exception to this particular obstruction; it is not a claim of source reachability, and additional root Phase6 and actual denominator constraints may exclude it.

## 3. Why resonance cannot simply be omitted

There is a concrete resonant affine ray in the producing strip:

    q=16, r=35, b1=210, b0=242,
    D=5*2^(24k+21)-3.

The scaled virtual y(k) is identically zero, so the coefficient-controlled code consists of H forever. On the actual source, V=D+3=5*2^m with m=24k+21. The inverse path H^m ends at V=5 (second coordinate 2), with positive first coordinate. Every guard holds because reverse H increases the first actual coordinate and decreases the second, and the reconstructed forward H is legal. The target A is even, D=1 mod 6 and D is in the producing strip; Phase6 along the reversed path follows by alternating V parity and mod 3. Thus this is a genuine prepared pure-High feeder, matching the earlier single-feeder classification. The prepared starting anchor is not known to occur on the authentic root orbit.

This example demonstrates that an all-affine-ray density-zero theorem without a resonance exception would be false at the local inverse level. The substantive reduction is to a finite rational resonance calculation instead of an assumption about the actual length of a feeder.

## 4. Effective classification and unscaled phase constraints

[affine_ray_resonance.cjs](affine_ray_resonance.cjs) implements the criterion without constructing B. The rational code is generated directly at letter boundaries: an even residual numerator consumes H; an odd numerator must have another odd residual after one digit, and consumes F. A map from residual numerator to letter index detects the preperiod and period. The k-coefficient of y is -7*2^g times the signed residual numerator, so repeated residual implies repeated coordinate coefficients.

A simpler resonance computation avoids general rational arithmetic. After one period, with DeltaN=7qS and observed integer DeltaY, set E=(P-1)DeltaY-Q DeltaN. The next period gives E'=E/P. If E!=0, after floor(v2(E)/t)+1 divisions it cannot remain integral. Therefore the code cannot match a feasible word beyond a computable finite prefix. If E=0, boundary drift is fixed, and a second period tests integrality of drift at every intermediate position. Thus each periodic phase has an exact expression

    x=x1*k+x0+dx*i, y=y1*k+y0+dy*i,

where i is the cycle index; the preperiod has dx=dy=0.

To recover actual source integrality and Phase6, let e=v2(q). Whenever the weight p is small enough that 24k+25-p>=e+1, the homogeneous B terms vanish modulo 2^(e+1). Since actual inverse coordinates have only dyadic denominators, they are integral iff 2^e divides both scaled virtual coordinates. Their parities then equal those of x/2^e and y/2^e. The remaining phase rule is that the reduced coordinates cannot both be odd. This uses initial actual Phase6 and the preserved mod-3 phase transition; it does not replace the required initial actual integrality or Phase6 check.

For an indefinitely repeatable virtual code, every phase must have dx,dy divisible by 2^e, and x1*k+x0,y1*k+y0 divisible by 2^e. The latter linear congruences are individually solvable as dyadic residue classes and their intersection is either empty or a single dyadic class k=r0 mod M. On that class each reduced coordinate parity depends only on the parity of (k-r0)/M and of i. Thus testing i=0,1 and k=r0,r0+M at every phase suffices; the surviving classes have modulus 2M. Any incompatibility is witnessed within the preperiod and two periods. The implementation uses this compressed congruence method, not an exponential enumeration of residues.

For a resonant allowed k class, if the initial actual point is integral, in the producing strip and in Phase6, the coefficient-controlled word supplies a genuine guarded local inverse crossing at all even L<=24k+18 for which 24k+25-(L+1)>=e+1. The maximum admissible threshold is therefore reduced by at most a fixed constant depending on q (round down to even). The guard barrier from MovingTargetInverse.md applies to every prefix. For off-class k, a finite forbidden prefix yields the original uniform valuation bound and density-zero count. These assertions classify the coefficient-controlled local mechanism, not the authentic root orbit.

Example commands:

    node affine_ray_resonance.cjs 16 35 210 242
    node affine_ray_resonance.cjs 2 3 0 1

The first reports period H and scaled drift (112,0), both parity classes allowed; the second reports a finite forbidden odd binary run. The code is exact BigInt, not independently Lean-verified. 
