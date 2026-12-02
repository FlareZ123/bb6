# F321: no ultimately periodic infinite positive virtual inverse word

**Status:** exact finite computation combined with a mathematical reduction, executed in the JavaScript runtime on 2 December 2026. Not a Lean-accepted theorem or an F321 decision. Unlike the previous bounded Far-to-one scan, this covers every producer offset and every possible period length for the positive virtual inverse dynamics. The finite-word repetition corollary below applies to actual necessary inverse windows. The remaining obstruction is genuinely aperiodic.

**Prior independent work / precise novelty:** Agent2's [VirtualAperiodicity.md](../agent2-f321-diagonal/VirtualAperiodicity.md) already excludes all eventual periodic words when y is nonzero modulo 3, including the authentic producer family, and gives a finite repeat bound with RHS 2(N+14S). The present proof extends the classification to *all* positive integer coordinates, identifies the sole possible mixed cyclic word even without the mod-3 guard, excludes it by mass modulo 7, and sharpens the repeat bound to 2(N+7S). It is not a first periodic obstruction for authentic F321 producers.

## Setting and theorem

Use the source-accepted finite-window interface in [MovingTargetVirtualExact.lean](../agent31-f321-reset-history/MovingTargetVirtualExact.lean) and [MovingTargetInverse.md](../agent31-f321-reset-history/MovingTargetInverse.md). The necessary virtual inverse dynamics are

    H(x,y) = (x+y/2+7, y/2),        weight 1, rank cost 1,
    F(x,y) = (x/4, y+3x/4+42),      weight 2, rank cost 6.

An integral H requires even y and an integral F requires 4|x. The extra source phase guard may be dropped for this theorem. Let N=x+y. Each move increases N by seven times its rank cost, so N mod 7 is invariant. Every non-Equal dangerous producer starts at x=42k+44, y=126k+146+14s, N=168k+190+14s=1 mod 7.

**Theorem (computer-assisted).** For positive integer initial x,y with N not divisible by 7, no infinite integral H/F trajectory has an ultimately periodic letter sequence. Pure H and pure F repetitions are impossible by divisibility of positive y and x respectively. For mixed words, the only primitive periodic bit-code orbit permitting integral drift has denominator 7 and weight 3, corresponding to FH or HF. Its affine trajectory requires N=0 mod 7.

## 1. Integer drift and reduction to a primitive bit period

Encode letters from low bit to high bit by H=0 and F=11. For a finite period w of weight t, write P=2^t, Q its bit code (0<=Q<P), S its rank cost. Define J by starting at zero and appending F at current weight p and rank cost R with increment (3R+24)*2^p; H makes no increment. Direct induction gives

    N' = N+7S,
    P y' = y+Q N+7J.

For period-boundary states indexed by i, D=7S and N_i=N_0+iD. Solving this first-order recurrence gives

    y_i = a*i+b+e/P^i,
    a = Q D/(P-1),
    (P-1)b = Q N_0+7J-P*a.

If all y_i are integers, successive integer differences converge to a; hence a is an integer and the differences eventually equal a. Thus e=0. Necessarily, the reduced denominator d of Q/(P-1) divides 7S.

For a mixed code, the infinite cyclic binary word has zeros and its runs of ones all have even length. If its primitive binary period is shorter than the original period, rotate to a zero (an H boundary). The primitive period is then itself a legal H/F word; use that period instead. Reversing bit order preserves cyclic even-run legality. For the reduced slope q/d of a primitive mixed word, d is odd, d>=3, and t=ord_d(2), because its ordinary rational binary expansion has exactly this primitive period. The code includes at least one H and F, and if c is the number of F letters, S=t+4c with 0<c<t/2. Hence

    d | 7S,        t < S < 3t,        d < 21t.

## 2. A finite universal denominator bound

Let n=ceil(log2 d). The t rotations of the primitive repeating binary code correspond to the distinct reduced numerators 2^j q mod d. Their rational values in [0,1) differ by at least 1/d >= 2^-n, so their length-n binary prefixes are all distinct.

Every prefix is a substring of a cyclic word whose one-runs have even length. A substring may start at either the even or odd one-run phase. In the two-state automaton, even permits 0 (remain even) or 1 (move odd), and odd permits only 1 (move even). Allow both ending states. The length-n word counts from the two starting states are F_(n+2) and F_(n+1), respectively, with F_0=0,F_1=1. The intersection consists of the all-ones word, since the first zero fixes the starting phase. Their union has F_(n+3)-1 words. Thus

    t <= F_(n+3)-1,
    2^(n-1) < d < 21t <= 21(F_(n+3)-1).

At n=21, the right side is 973,707 < 1,048,576=2^20. For larger n the right side grows by a factor less than 2 (F_(n+4)-1 < 2*(F_(n+3)-1)), so there can be no solution. At n<=20 we obtain the universal finite search bound

    d <= 21*(F_23-1) = 601,776.

This bound applies to all periods, not only periods below some experimental length cutoff.

## 3. Complete finite classification

The exact [periodic_inverse.cjs](periodic_inverse.cjs) enumerates all odd d in the proven range. A totient/smallest-prime-factor sieve and modular exponentiation calculate t=ord_d(2). Discard d failing the preceding Fibonacci bound or not dividing 7S for any possible S=t+4c, 0<c<t/2. For each remaining d, enumerate the disjoint orbits of multiplication by 2 on reduced nonzero numerators. The orbit length is t. Long division generates each cyclic binary word; the even-run condition includes the wrapped first and last runs. For a legal word with h one-bits, check S=t+2h against the possible S list.

Exact output:

- 378 denominators after all arithmetic filters.
- 3,856 reduced numerator orbits.
- Two cyclic even-run orbits on these denominators: d=7, t=3, S=7, bits 011; and d=133, t=18, S=34, bits 000000011110110011.
- Only d=7 satisfies d|7S (133 does not divide 238).

All modular products are <=601776^2<2^53. The sieve, ranks, integer divisions and comparisons use exact integer-valued Numbers; the only bitwise operation is the 32-bit bit-length of d-1, which fits its domain. The modular-order procedure starts at phi(d), repeatedly divides by a prime only when the smaller exponent gives 1 mod d, and visits every prime divisor; this returns the exact order. The program was executed, not merely written. Reproduce:

    node im-results/agent50-f321-affine-batch/periodic_inverse.cjs

The sole surviving mixed primitive orbit is 011 (high to low); rotate or reverse to use FH in chronological order. For FH, P=8, Q=3, S=7, J=24, so D=49 and a=21. The e=0 intercept equation simplifies to 7y=3N. Thus 7|N. Since N mod 7 never changes, no positive trajectory with N=1 mod 7 can eventually enter this affine orbit. Pure H would require y divisible by arbitrarily high powers of 2; pure F would require the same of x. This completes the computer-assisted theorem.

## 4. Finite repetition bound (all producer offsets)

There is a quantitative consequence even though the source requires only a finite inverse suffix. Suppose a positive integral path with N_0 not divisible by 7 traverses r>=2 copies of any nonempty word w of weight t and rank S. Set P=2^t, D=7S. Define E_i=y_(i+2)-2y_(i+1)+y_i at period boundaries. The same recurrence gives P E_(i+1)=E_i. All E_i are integers, hence P^(r-2) divides E_0. Moreover E_0 cannot be zero: if it were, the boundary solution above would have e=0 and integer drift a. It would extend to integer boundary states for every i>=0, with nonnegative drifts for x and y because 0<=Q<=P-1. All intermediate states would be integral by inverting the period from its integer endpoint using H^-1(x,y)=(x-y-7,2y) and F^-1(x,y)=(4x,y-3x-42). They are positive by the forward virtual formulas. This would create the impossible infinite periodic trajectory. No phase guard is needed for this implication.

Since 0<y_i<N_0+iD, we have |E_0| <= 2(N_0+D). Therefore

    2^(t*(r-2)) <= 2(N_0+7S).

Equivalently any repeated block of weight t can occur consecutively at most 2+floor(log2(2(N_0+7S))/t) times. This bound applies at any interior point of a necessary inverse suffix; update N_0 to the mass at that point. It rules out a fixed-period pumping explanation of arbitrarily long inverse windows at fixed mass. It is not a bound on all possible nonperiodic words.

## Scope and next step

The source bridge establishes only a necessary finite virtual window for an authentic reached producer. No implication from infinite virtual paths to genuine F321 reachability is assumed. The classification is an exact computer-assisted mathematical obstruction, not kernel-certified; local shell and Python calls failed with ClientError before execution. Preserve it in intermediate research pending independent reproduction/formalization. It generalizes the previous fixed-offset finite scan but does not replace it; no literal decision, score-B Cover, or global Canonical37 decrement follows. A useful next target is an aperiodic-path obstruction or an authentic-root restriction on admissible inverse words, rather than a larger periodic-word scan.
