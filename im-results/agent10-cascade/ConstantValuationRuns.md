# Sharp prepared constant-valuation run-length law for #746

**Status:** new all-level quantitative paper theorem, with the integer residual composition, divisibility, exponent bound and second-difference identity kernel-checked locally in [ConstantRunPrecision.lean](ConstantRunPrecision.lean) (Lean 4.36.0-rc2, only standard axioms). [constant_valuation_runs.py](constant_valuation_runs.py) constructs exact rational cycle and robust-entry certificates and explicit upper-bound constants. It was executed for a=1,...,50. The real dynamics and its arithmetic source transport remain paper-level; no blank-root verdict or new Cover is claimed.

Let L_a(k) be the largest number of consecutive genuine successful resets of valuation a obtainable from any nonfatal prepared height of level k. For every fixed nonnegative integer a,

    floor((k - 4*log2(k+2))/(a+1)) <= L_a(k) <= k/(a+1) + C_a

for all sufficiently large k, where C_a is an effectively computable constant depending only on a. In particular L_a(k)=k/(a+1)+O_a(log k), and the leading coefficient is sharp. For a=0 the elementary upper bound is L_0(k)<=k+2 for k>=7. For a>0 the upper bound uses the robust ideal cycle established in [EventuallyConstantValuation.md](EventuallyConstantValuation.md), not any assumption that the actual constant-valuation block begins with a periodic level-increment word.

## 1. A finite precision-debt bound for a repeated full word

Fix a full token word of length p, with total denominator exponent H=sum(a_i+1)>0, A=sum(a_i)>0, and positive total level advance D. Set P=2^H, R=3^A, G=2^D. Composition of the exact source reset recurrence gives integer coefficients S,T,U such that one complete word acts by

    P*x_next = R*x + S*2^k + T*k + U,   k_next=k+D.

The coefficients are explicitly computable by the recurrence in the script. Assume the word occurs on a strict ideal normalized-slope cycle; the ideal block multiplier R/(PG)<1, so PG-R>0. Define its rational particular solution

    f(k) = alpha*2^k + beta*k + gamma,
    alpha = S/(PG-R),
    beta  = T/(P-R),
    gamma = (U-P*beta*D)/(P-R).

P-R is odd and nonzero. These definitions give P*f(k+D)=R*f(k)+S*2^k+T*k+U exactly. Choose the positive common odd denominator M=(PG-R)(P-R)^2. For any genuine segment consisting of n complete repetitions, x_i and k_i=k+iD integral, let

    y_i=M*(x_i-f(k_i)).

Then y_i is integral and P*y_(i+1)=R*y_i. Hence P^n*y_n=R^n*y_0; coprimality gives 2^(H*n) | |y_0|. If y_0 is nonzero and |y_0|<=2^(k+b), then

    n*H <= k+b.                           (1)

These three implications for an arbitrary integral residual path are the Lean declarations residual_compose, residual_pow_dvd and residual_precision_bound. The source band gives x_0<16*2^k and k<=2^k, so it suffices to take the word-specific integer b such that

    M*(16+|alpha|+|beta|+|gamma|) <= 2^b.

No evaluation of the large source height is needed to compute b.

There is one important exception: y_0=0. It must not be discarded by a generic divisibility argument. If n>=2, the three integral endpoint heights then equal f(k),f(k+D),f(k+2D). Their second difference is alpha*2^k*(G-1)^2, an integer. In particular if q is the reduced odd denominator of alpha/16, necessarily q|(G-1)^2. This second-difference identity is checked in Lean as second_difference. Thus any strict ideal word failing that denominator test cannot have y_0=0 in a genuine segment of two or more complete periods.

For more general excluded periodic words, one can instead test f(k+iD) mod 1 using its odd denominator M: (2^(k+iD) mod M, (k+iD) mod M) is periodic in i, with finite period dividing lcm(ord_M(2^D), M/gcd(M,D)). If there is no all-time integral progression for the word, the zero-residual case cannot persist past that period. This is a general finite repetition bound for excluded words, not just for constant a.

## 2. Why a constant-valuation ideal cycle always fails the zero-residual case

Let a>0 be fixed and let w be the primitive full token word of its ideal attracting cycle, as in EventuallyConstantValuation.md. The circular-gap argument of [PeriodicValuationGaps.md](PeriodicValuationGaps.md), sections 2–3, applies to this ideal cycle without assuming an infinite integer orbit: if q is the common reduced odd slope denominator, q divides Q=PG-R. There is exactly one additive event in the circular-gap cycle (constant valuation has one phase); composing from that event gives Q*g=R for one circular gap g whose denominator divides q. Since gcd(Q,R)=1, q=Q.

Each strict ideal token satisfies delta<=a, so D<=A. The slope product gives PG/R=product (1+1/z_i)>2^p, so R<2^(A+D). Hence

    Q > (2^p-1)*2^(A+D) >= 2^(2D) > (G-1)^2.

Thus q cannot divide (G-1)^2, ruling out zero residual after two full repetitions. This applies to every cyclic rotation of the ideal word, including its length-one cases. Together with (1), any genuine segment of n>=2 complete periods of that ideal word has n*p <= (k+b)/(a+1).

## 3. Effective uniform entry and upper bound

The preceding paper theorem proves that for fixed a>0 the closed ideal relation on [1/2,1] has a unique strict periodic attractor, and every generalized orbit reaches arbitrarily small trapping neighborhoods of that cycle. It also proves a uniform finite entry time T and persistence under sufficiently small perturbations. This assertion is effective:

* Iterate the ideal rational map from 3/4. It has eventual periodic branch itinerary. At increasing prefixes test repeated suffix words by computing their unique rational affine fixed point and checking every strict phase and branch, including primitive distinctness. This search terminates.
* Choose a rational radius r of disjoint neighborhoods of the computed cycle points (in the script, one eighth of the least boundary margin or point separation). Check exactly that the correct branch maps each neighborhood with multiplier <=2/3 and that all wrong branches are excluded even after an error r/16.
* On the entire closed band, propagate unions of closed rational intervals using all candidate increments 0<=delta<=a+1, the affine map z -> 3^a(z+1)/2^(a+1+delta), additive error in [-epsilon,epsilon], and intersection with [1/2,1]. Merge overlapping intervals. If at some T the union is strictly inside the open trap, it certifies uniform robust entry in at most T steps. A diagonal search of smaller rational errors and larger finite horizons terminates by the compact closed-graph proof; the exact zero-error image has strict inclusion, which persists for small errors.
* Choose K>=4 so the exact source error at every level k'>=K is <=epsilon, using the decreasing envelope [2*3^a/2^(a+1)+2*k'+3]/2^(k'+4).

Thus for an arbitrary genuine constant-a block starting at level k>=K, either its length is <T or it enters the trap within T steps. Its entry level k1 satisfies k1<=k+(a+1)T by the source level cap. The remaining full tokens must follow a cyclic rotation of the ideal word; write their length as n*p+s, 0<=s<p. If n>=2, (1) gives n*p<=(k1+b)/(a+1). If n<2 its length is <2p. Taking the maximum b over all cyclic rotations, one valid explicit bound is

    L_a(k) <= k/(a+1) + 2*T + 2*p + ceil(b/(a+1)),  k>=K.

The algorithm reports K,T,p,b and this additive constant. This is an upper bound on **every** genuine finite constant-a block, not just on a chosen infinite trajectory; it follows from a uniform finite trap. For the finitely many smaller starting levels an enlarged C_a can be obtained by finite source enumeration up to level K (strict height increase and positive-a level increase), but the asymptotic statement already holds at k>=K.

For example, the exact certificate generator gives:

| a | ideal increment word (cyclic) | K | T | upper additive constant |
|---:|---|---:|---:|---:|
| 1 | 1 | 14 | 4 | 14 |
| 2 | 1,2 | 17 | 6 | 25 |
| 3 | 2 | 13 | 3 | 13 |
| 4 | 3,3,2 | 18 | 6 | 32 |

The proof of all-a termination depends on the published rational two-interval rotation theorem, as explained in EventuallyConstantValuation.md. The finite certificates for individual a only require exact rational interval calculations. They need no oracle for that theorem.

## 4. Zero-valuation run: an elementary sharper upper bound

At a fixed level k let v=2k+5 and let the positive even deficit be d=Q(k)-x. The source band gives 2v<d<8*2^k+2v-2. Every a=0 reset halves this deficit until it either stops being even-integral or exits the level. If a run has no level exit, its length is at most v2(d)-1, which is <=k+2 for k>=7.

If it first exits after n steps, its reduced deficit d0=d/2^n satisfies v<d0<=2v and is even. The new level is k+1 and the new deficit is exactly 16*2^k+d0+2. Its valuation equals v2(d0+2), since d0+2<16*2^k. The source theorem forbids two consecutive even level exits starting at k>=7, so any remaining r zero tokens stay at level k+1 and satisfy 2^(r+1)<=d0+2. Consequently

    2^(n+r) <= d*(d0+2)/(2*d0) < 8*2^k

for k>=7 (indeed d<9*2^k and (d0+2)/d0<=1.1). Therefore n+r<=k+2, also when the run stops at its first exit. This establishes L_0(k)<=k+2 with no ideal-cycle assumption.

## 5. Matching asymptotic lower bound from exact prepared-word counts

Use [FiniteBlockValuationLaw.md](FiniteBlockValuationLaw.md). For a prescribed length-r word consisting only of a, total denominator H=(a+1)r, the number of prepared odd starts realizing the virtual word differs from N_k*2^(-H) by at most L_r=1+r(r+1)/2, with N_k=4*2^k-1. For each fixed prefix i, the forced real itinerary has at most L_i level vectors. Its affine map is strictly increasing on each interval, so at most one start on that interval hits the fatal gate at that prefix. Thus at most sum_{i=0}^r L_i <= (r+1)L_r starts of the prescribed full word have any fatal prefix (including the endpoint). No independence or large-horizon probability approximation is used.

Take r=floor((k-4*log2(k+2))/(a+1)) for sufficiently large k. Then N_k*2^(-H)>3*(k+2)^4, whereas L_r+(r+1)L_r=O(k^3). There exists a prepared start with this entire genuine nonfatal constant-a block. This proves the matching leading coefficient and shows why a k-independent upper bound cannot hold for arbitrary prepared starts.

## 6. Consequences and limits

For every fixed valuation cap A0, a successful path using only a<=A0 needs at least logarithmically many constant-valuation runs to reach an unbounded level: a run beginning at high k can advance by at most (a+1)L_a(k)<=k+C, with a uniform finite C over the capped alphabet. Thus consecutive run-start levels grow at most by k->2k+C. This is deterministic and holds for prepared trajectories.

It does not bound the authentic root's valuations or prove its safety. The upper and lower bounds describe extreme constant blocks, not typical word statistics. The finite source-certified cutoff remains 1,554,323. The new quantitative method is useful for pruning candidate long periodic suffixes or analyzing their required precision, without extrapolating any finite root simulation.
