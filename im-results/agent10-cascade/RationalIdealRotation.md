# Rational ideal rotation for every periodic valuation word

**Theorem (3 December 2026; new paper proof).** For every nonzero finite periodic valuation word of the exact #746 reset recurrence, with arbitrary length, valuation sizes and zero runs, the associated ideal monotone lift has **rational rotation number**. It follows from [IdealRotationWitness.md](IdealRotationWitness.md) that every infinite genuine reset trajectory with eventually periodic valuations has eventually periodic full tokens (valuation AND level increment). The converse is immediate. In combination with [TwoPositiveAbsoluteGamma.md](TwoPositiveAbsoluteGamma.md), this **excludes every infinite genuine eventual valuation word with at most two positive entries per primitive period, with no bound on either valuation or the zero runs**. The all-zero eventual word is also impossible because levels must tend to infinity. The earlier uniform/separated-seam and finite 4096 census restrictions are no longer necessary for this theorem.

The new number-theoretic ingredient is an irrationality theorem for positive finite sums of shifted exponential floor series with base 3^A/2^B. It uses the classical p-adic Subspace Theorem, in the sparse-difference style of Luca–Ouaknine–Worrell, [Transcendence of Hecke–Mahler series](https://doi.org/10.1112/blms.70033) (2025), but the exponential coefficients and several arbitrary intercepts here are not the polynomial-coefficient hypothesis of their main theorem. The adaptation and proof are given explicitly below; no general multi-interval contraction rationality result is assumed.

**Scope:** this is a mathematical argument over the ideal dynamics and its established genuine-reset transfer, not a Lean/source-certified result, not a claim that the actual blank-root orbit is eventual periodic, not a proof of nonhalting, and not an unconditional weighted Cover. The irrational branch of the earlier monotone-lift criterion is now eliminated on paper. General primitive valuation words with three or more positive phases still require full-token arithmetic obstructions; nonperiodic valuations remain entirely possible. The certified root cutoff is unchanged.

## 1. Positive finite shifted floor-series lemma

Let A>=1, B>=1 be integers, r=3^A/2^B, theta an irrational real number in (0,1), and gamma=r*2^(-theta)<1. Fix M>=1, positive rational c_1,...,c_M, and arbitrary real alpha_1,...,alpha_M. Then the convergent real series

    S = sum_(n>=0) r^n u_n,
    u_n = sum_(j=1)^M c_j 2^(-floor(n theta + alpha_j))

is irrational.

Only rational irrationality is needed; no transcendence claim is made. We give all details because the usual single-series theorem does not automatically imply a sum of arbitrary translates.

### 1.1 Sparse one-sided differences

Suppose S is rational. Take the unbounded subsequence of continued-fraction convergent denominators q of theta for which p/q<theta, and put epsilon=q theta-p>0. Thus epsilon tends to zero and for every integer 0<t<q,

    ||t theta|| > epsilon.

Discard the finitely many q with epsilon>=1/2. Define

    w_(q,n) = 2^p u_(n+q) - u_n,
    xi_(q,n) = r^n w_(q,n),
    Z_q = 2^p r^(-q),
    P_q = sum_(0<=n<q) r^n u_n,
    E_q = Z_q P_q.

Then

    (Z_q-1) S - E_q = sum_(n>=0) xi_(q,n).              (1)

For each j, the jth summand of w_(q,n) is zero except when {n theta+alpha_j} belongs to [1-epsilon,1), in which case it equals -c_j 2^(-floor(n theta+alpha_j)-1). In particular all nonzero terms have the same negative sign, so no support cancellation is possible. Each nonzero xi has the form

    xi_(q,n) = C_(q,n) 3^(A n) 2^(-B n-floor(n theta)),  (2)

where C_(q,n) lies in a fixed finite set of strictly negative rational numbers: each floor difference floor(n theta+alpha_j)-floor(n theta) takes at most two integer values, and the set of active j is finite. Thus there are constants 0<c<C independent of q,n such that

    c gamma^n <= |xi_(q,n)| <= C gamma^n

for every nonzero xi.

For any fixed j two indices hitting its short interval must differ by at least q: otherwise their circular distance is strictly less than epsilon, violating the best-approximation property. Hence every integer interval of length q containing q consecutive indices contains at most M support elements. The support is infinite by density of irrational rotation. For each fixed n, w_(q,n) is eventually zero, because each fixed fractional part is strictly less than 1. If

    m_1 < m_2 < ... 

enumerate the support (dependence on q suppressed), then m_1 tends to infinity. This is the reason for using convergents from below rather than allowing both signs of epsilon.

### 1.2 Choose a bounded number of isolated terms

Fix a sufficiently large constant K>2 A log(3)/(-log gamma), with K>=1. Let m_j be the first support index >=Kq. By the preceding window count, j is bounded independently of q. Among m_j,...,m_(j+M) there is a consecutive gap at least q/M: otherwise M+1 indices would lie in an interval of span <q. Choose ell in [j,j+M-1] for which that gap occurs. Then

    m_ell >= K q,   m_(ell+1)-m_ell >= q/M,

and ell is bounded. Pass to an infinite subsequence with ell fixed.

For each of the finitely many consecutive gaps among the first ell indices, pass to a subsequence where the gap is either a fixed bounded integer or tends to infinity. Merge consecutive indices joined by fixed gaps into clusters. In each cluster the offsets from its first index are fixed. By (2), after a further finite-subsequence selection the ratio of each term to the common factor 3^(A n) 2^(-B n-floor(n theta)) of the cluster's first index n is a fixed rational number: the offsets are fixed, the C's range over a finite set, and the floor differences at fixed offsets range over finite sets. The sum of the ratios is nonzero since all terms are negative.

Consequently, along a single infinite subsequence, the retained sum is

    sum_(i=1)^s eta_i,
    eta_i = b_i 3^(A n_i) 2^(-B n_i-floor(n_i theta)),

where s and the nonzero rational b_i<0 are fixed. The cluster first indices satisfy n_1->infinity, n_(i+1)-n_i->infinity, and n_s=m_ell-O(1). The tail beyond the retained terms has absolute value at most

    C' gamma^(m_(ell+1)).                              (3)

This clustering is essential for arbitrary different intercepts: their short-interval hits can be close, so a uniform lower bound on *all* inter-hit gaps would be false.

### 1.3 Subspace Theorem step

Take a finite set of places V of Q containing infinity, 2, 3 and the primes occurring in the numerator or denominator of the c_j and b_i. The vector

    x_q=(1,Z_q,E_q,eta_1,...,eta_s)

consists of V-integers (indeed all entries except E_q are V-units). E_q>0. Consider the fixed rational linear form (under the assumption S is rational)

    L(x_q)=S Z_q-S-E_q-sum_i eta_i.

By (1) and (3), |L(x_q)| at infinity is at most C' gamma^(m_(ell+1)).

We use the standard rational S-integer special case of the p-adic Subspace Theorem: take coordinate linear forms at every place, except replace one form at one place by a fixed linear form having nonzero coefficient at that coordinate. The vectors for which the product of all these absolute values is <= H(x)^(-delta), for fixed delta>0 and projective multiplicative height H, lie in finitely many proper rational linear subspaces. This is also the special case stated as Theorem 2 in the published Luca–Ouaknine–Worrell paper cited above (Theorem 1 in [arXiv v2](https://arxiv.org/html/2412.07908v2)).

Replace the E coordinate form at infinity by L (coefficient -1). All other coordinate factors apart from E cancel by the product formula for V-units. For E, expand

    E_q = sum_(0<=n<q) sum_j
          c_j 3^(A(n-q)) 2^(B(q-n)+p-floor(n theta+alpha_j)).

Because p=q theta-epsilon, the exponent of 2 in every summand is >=(B+theta)(q-n)-epsilon-alpha_j, hence bounded below independently of q. Therefore v_2(E_q) is bounded below. At 3 each summand has valuation >=-Aq+min_j v_3(c_j). At any other finite place the factors 2 and 3 are units, so its absolute value is bounded by the maximum of the finitely many |c_j| there. In particular

    product_(v in V, v != infinity) |E_q|_v <= C'' 3^(Aq).

The full product of linear forms is therefore <=C''' gamma^(m_(ell+1)) 3^(Aq), which is at most C''' gamma^(m_ell/2) by m_ell>=Kq. All the coordinates have logarithmic heights O(m_ell+q): this follows directly from their displayed powers and, for E_q, its q-term rational sum with common denominator at most exponential in q. Equivalently bound each absolute value at the fixed finite places and at infinity by exp(O(m_ell+q)). Thus H(x_q)<=exp(C_4 m_ell) for some fixed C_4>0. Since m_ell->infinity, the Subspace Theorem hypothesis holds with a fixed sufficiently small delta>0.

There is consequently a fixed nonzero rational linear form F with F(x_q)=0 for infinitely many q in our subsequence.

### 1.4 Eliminate the prefix coordinate, then contradict the gap

The coefficient of eta_s in F must be zero. Otherwise its summand would have uniquely smallest 2-adic valuation for all sufficiently late q in this subsequence. Indeed

    v_2(eta_i)=-(B+theta)n_i+O(1),

the successive cluster gaps tend to infinity, v_2(E_q) is bounded below, v_2(Z_q)=Bq+p grows, and the constant coordinate has valuation zero. Fixed nonzero coefficients of F change these comparisons only by constants. A rational sum with a uniquely least 2-adic valuation cannot vanish.

In contrast the E coefficient of F must be nonzero. Without E, the remaining nonzero coordinates are asymptotically separated in their real absolute values:

    |Z_q| ~ gamma^(-q) up to bounded positive factors,
    1,
    |eta_1| ~ gamma^(n_1), ... , |eta_s| ~ gamma^(n_s).

Each ratio of the next to the preceding size tends to zero, since n_1->infinity and all inter-cluster gaps grow. Any nonzero fixed linear combination therefore has a dominant term and cannot vanish infinitely often.

Add a suitable rational multiple of F to L to obtain L' with no E coordinate. Its coefficient of eta_s is still -1. On the infinite zero set of F, L'(x_q)=L(x_q). The same real size separation gives

    |L'(x_q)| >= c' gamma^(n_s)

eventually, whereas (3) bounds it by C' gamma^(m_(ell+1)). Since m_(ell+1)-n_s->infinity, their ratio tends to zero, contradiction. This proves the lemma.

## 2. A rational point with an infinite strict ideal past if rotation were irrational

Use the exact phase lift and closed relation from [IdealRotationWitness.md](IdealRotationWitness.md). Fix W=(a_0,...,a_(L-1)), A=sum a_i>0, H=A+L, d_i=floor(log2((3/2)^a_i)), D0=sum d_i. The ideal recurrence on z in [1/2,1] is

    z_(i+1)=3^a_i (z_i+1)/2^(a_i+1+delta_i).

At each step the permitted delta is d_i or d_i+1 (the closed relation may include endpoint choices). Singularities are the endpoints and any interior branch seam, all rational. Away from singularities, the ordinary normalized map agrees with the strictly increasing right-continuous lift l_i on x=2z-1, with integer advance delta_i-d_i. Every normalized branch has slope <=2/3: for a positive low branch its existence implies c<=2/3, a positive high branch has slope c/2<1/2, and the zero ordinary branch has slope 1/2.

Write F=l_(L-1) o ... o l_0 and rho for its rotation number. Suppose rho is irrational.

Take an ordinary ideal forward orbit. If its late states stay at least some fixed distance eta>0 from the finitely many phase singularities, compactness gives two sufficiently late same-phase states at distance <eta. Their future branches must agree by induction (the initial point and its successor trajectories are separated from the seams), and their distances shrink. Hence their full token suffixes agree after a fixed positive shift which is a multiple of L. The resulting eventually periodic high bits would give rational rotation by the displacement limit, a contradiction.

Thus some subsequence of arbitrarily late states at a fixed phase tends to a singular point. By successive compact subsequences of the previous states, and selecting the finitely many token choices at each finite past depth, obtain an infinite backward path in the closed ideal relation terminating at that rational singular point. There can be only finitely many singular occurrences along this path: a repeated same-phase singular would form a closed-relation cycle, prohibited by the odd and 3-coprime cycle denominator argument of IdealRotationWitness.md, section 1. Choose a past state strictly before all those occurrences. Its z-coordinate is rational, because it is obtained from the rational singular point by finitely many inverses of rational affine branches of nonzero slope. Every state up to and including this earlier state is strict.

Rotate the period W so that this rational strict endpoint is phase 0, and call its time 0. We now have a strict ideal path at every integer time i<=0, with z_0 rational. The rotation number of the rotated return is still rho: a phase prefix P commutes with the respective returns as P F=F_rot P, and P(y)-y is bounded, so the displacement limits agree. All negative-time states follow the ordinary lift, not any ambiguous endpoint branch.

## 3. Mechanical integer-part formulas for the entire past

Let K_0=0 and K_(i+1)-K_i=delta_i for i<0; these are integer level *offsets*, not assumed actual source levels. Let J_0=0 and J_(i+1)-J_i=delta_i-d_i. Then Y_i=2z_i-1+J_i satisfies the exact lifts and floor(Y_i)=J_i. At time -nL+j for n>=1 and 0<=j<L,

    Y_(-nL+j)=P_j(Y_(-nL)),
    P_j=l_(j-1) o ... o l_0, P_0=id.

The monotone rotation coordinate

    h(y)=limsup_(m->infinity) (F^m(y)-m rho)

is finite by the bounded displacement theorem of IdealRotationWitness.md. It is nondecreasing, satisfies h(y+1)=h(y)+1, and h(F(y))=h(y)+rho. In particular h(Y_(-nL))=h(Y_0)-n rho. No strict injectivity or smoothness of h is assumed.

For each j let b_j be the unique cut for P_j(y) crossing the integer 0, defined as inf{y:P_j(y)>=0}. Strict monotonicity and the degree-one property imply: for y<b_j+m, P_j(y)<m; for y>b_j+m, P_j(y)>m. When h(y)-h(b_j) is nonintegral, the same inequalities follow from monotonicity of h, so

    floor(P_j(y))=floor(h(y)-h(b_j)).

At y=Y_(-nL), the possible exceptional equality of h-coordinates can occur for at most one n per phase, since rho is irrational. Thus, except for finitely many n,j, putting alpha_j=h(b_j)-h(Y_0),

    J_(-nL+j) = floor(-n rho-alpha_j)
               = -floor(n rho+alpha_j)-1.

If d_<j=sum_(t<j)d_t, then

    K_(-nL+j) = -n D0+d_<j+J_(-nL+j).

Write rho=m0+theta, m0=floor rho, theta in (0,1) irrational. This gives

    2^K_(-nL+j)
       = 2^(d_<j-1) 2^(-n(D0+m0)) 2^(-floor(n theta+alpha_j)).   (4)

There is at most one omitted n for each j; its actual contribution below is a rational number.

## 4. The rational endpoint contradicts the floor-series lemma

Set R_i=3^a_i/2^(a_i+1), R=3^A/2^H, and U_i=2^K_i z_i. The ideal affine equation becomes

    U_(i+1)=R_i U_i+R_i 2^K_i.

Let T_j=product_(t=j)^(L-1) R_t. Iterating from -nL to 0 gives the exact identity

    z_0 = R^n 2^K_(-nL) z_(-nL)
          + sum_(m=1)^n sum_(j=0)^(L-1) R^(m-1) T_j 2^K_(-mL+j).

The first term tends to zero because its factor R^n 2^K_(-nL) is the product of nL normalized slopes, <=(2/3)^(nL). By (4) and an nth-root limit of this factor,

    r=R/2^(D0+m0)=3^A/2^(H+D0+m0),
    gamma=r 2^(-theta) <= (2/3)^L <1.

Here m0>=0 since high bits are nonnegative, so the binary exponent is positive. Taking the limit and substituting (4) yields, up to a finite rational correction,

    z_0 = sum_(m>=1) r^m sum_(j=0)^(L-1)
              c_j 2^(-floor(m theta+alpha_j)),
    c_j=(T_j/R) 2^(d_<j-1)>0 rational.

Starting this sum at m=0 only adds a rational constant. It has exactly the hypotheses of section 1 and is irrational. Adding finitely many rational corrections cannot make it rational. This contradicts the rationality of z_0. Hence rho is rational for every such W.

## 5. Consequences and scope

1. The preceding theorem and the rational-rotation criterion/closed-relation robustness of IdealRotationWitness.md establish: eventual periodic valuation forcing on an infinite genuine #746 reset orbit is **equivalent** to eventual periodic full tokens. No bound on a, zeros, length, or the number of phase seams is required.
2. The existing all-parameter arithmetic full-period exclusion in TwoPositiveAbsoluteGamma.md now excludes every eventual valuation word with <=2 positive primitive phases. This is stronger than the finite 4096 census and the unbounded same-side subfamilies. The one-positive and constant cases are included.
3. For every fixed finite W, the exact linear-piece ideal-cycle witness search in IdealRotationWitness.md now terminates if allowed to increase the tested return period without a cap. No effective bound on that period is furnished by the Subspace Theorem. This termination statement concerns ideal cycles, not genuine integer cycles.
4. Combined with PresburgerPeriodicity.md, an infinite genuine orbit admits an ordinary Presburger-definable safe invariant in (h,k,2^k) precisely when its valuations are ultimately periodic. It remains open whether the actual blank-root orbit is infinite or periodic, and whether any primitive word of >=3 positives can satisfy all three affine-coordinate integrality constraints.
5. The proof is deliberately recorded as intermediate paper mathematics for independent review. It does not change Canonical37, the H484/Raw10 advisory route, the source-certified fatal-index cutoff, or the conditional weighted Cover. The meaningful next task is the remaining full-period arithmetic or a genuinely nonperiodic rooted late-fatal obstruction; another finite ideal-seam census is unnecessary.
