# Effective repetition bound for prime equal-count split families

**Theorem (3 December 2026; paper proof).** For a hypothetical successful infinite periodic full-token itinerary of #746, suppose its primitive valuation word has c>=2 actual split phases, all with the same number h* of high-increment occurrences among its b repetitions. If c is prime, or more generally gcd(c,s,B)=1 with notation below, there is an explicit repetition bound depending only on c, not on valuation magnitudes, primitive word length, zero runs or uniform phases. For c=3 it gives **b<=7 when b=1 mod 3, and b<=17 when b=2 mod 3**. In the prime case the main new step excludes every zero-resultant resonance by conjugating the affine blocks and using the normalized affine-word injectivity from [TwoSplitRepeat.md](TwoSplitRepeat.md).

This is an effective split-count theorem, distinct from the non-effective fixed-positive-count [SparsePeriodicFiniteness.md](SparsePeriodicFiniteness.md). It does not bound b for arbitrary unequal high counts, exclude every period, or decide the authentic root.

## 1. Uniform spacing of additive gap events

Use the block grouping of [TwoSplitRepeat.md](TwoSplitRepeat.md), now with c blocks indexed cyclically modulo c. Each ends in an actual split and is otherwise uniform. Let s_i,L_i be its primitive valuation sum and length, B_i=s_i+L_i+d_i its low normalized binary exponent (d_i is the sum of smaller/uniform increments), C_i its positive odd normalized affine constant, R_i=3^s_i. The slope map is

    z'=(R_i z+C_i)/2^(B_i+epsilon).

Here epsilon is the high bit, equal to 1 precisely when the sorted slope index j plus h* wraps modulo b. The low branch occurs at some strict-band state; every token multiplier along it is z'/(z+1)<2/3. Hence R_i<2^B_i, and also C_i<2^B_i from its output z'<1.

Put s=sum s_i, L0=sum L_i, S=s+L0, B=sum B_i, d0=B-S, D=b d0+c h*, H=2^D-1, Q=2^(bS+D)-3^(bs). The standard periodic slope and second-coordinate constraints are

    b lambda s<D<b lambda S, lambda=log2(3/2)<117/200,
    q | Q, q<=r_den H, r_den | |2^S-3^s|,
    B<(1+lambda)S, S>=3c.

The final lower bound uses s_i>=2, L_i>=1 for each actual split. Write M=max(2^S,3^s); r_den<M<=2^((1+lambda)S).

The primitive full-token period requires the phase-index permutation after c blocks (rotation by c h*) to be one b-cycle. Thus gcd(b,c h*)=1, and in particular gcd(b,c)=gcd(b,h*)=1. The additive circular gap event is exactly when its associated endpoint index is b-1. Since every block rotates by h*, the events occur precisely every b blocks. Let

    b=p c+u, 1<=u<c.

The next additive event starts at phase i+u; gcd(u,c)=1. Each segment includes p complete primitive block words and u consecutive blocks starting at i. The number of high wraps in these b steps is exactly h*, because the index returns to b-1.

Write B_(i,u), s_(i,u) for the sum of the corresponding u consecutive block exponents and valuations. Define

    X=2^(p B+h*), Y=3^(p s),
    T_i=2^B_(i,u), R'_i=3^s_(i,u),
    K_i=3^(s_(i,u)-s_i) C_i.

The additive event at the first block followed by ordinary gap steps yields the exact segment equations for the positive gap numerators N_i<q:

    X T_i N_(i+u)=Y (R'_i N_i+K_i q).                   (1)

The products of T_i and R'_i over all c phases are 2^(uB), 3^(us), respectively, since each block is counted u times. The coefficient K_i is strictly less than T_i: all its ternary block factors and its first C_i are less than their corresponding low binary factors.

## 2. A small polynomial resultant independent of p

Enumerate the starting phases i_j=i_0+j u mod c, j=0,...,c-1. Define integer polynomials

    F(x)=2^(uB) x^c-3^(us),
    G(x)=sum_(j=0)^(c-1) g_j x^j,
    g_j=K_(i_j) (prod_(l>j) R'_(i_l)) (prod_(l<j) T_(i_l)).

All g_j are positive and strictly less than 2^(uB). Composing (1) with x=X/Y gives F(x)N_(i_0)=q G(x). On multiplying by Y^c,

    Q N_(i_0)=q G_h,   G_h=Y^c G(X/Y) in Z,

because 2^(uB) X^c-3^(us)Y^c=2^(bB+c h*)-3^(bs)=Q. Let g=gcd(Q,G_h). Then Q | g q. Since Q is coprime to 6, Y is invertible modulo g; x=X/Y modulo g is a common root of F,G. Thus

    g | Res(F,G).                                      (2)

This divisibility can be seen directly: multiply the Sylvester coefficient matrix by the column of powers of x from 1 to x^(2c-2), modulo g. Every row evaluates a shifted F or G and is zero. Multiplying by the adjugate, the first coordinate gives its determinant zero modulo g. No factorization or root computation is required to apply (2) to a concrete word.

When the resultant is nonzero, its determinant has c-1 rows from F and c rows from G. The Euclidean row norm bounds are sqrt(2)*2^(uB) and sqrt(c)*2^(uB), respectively. Hadamard gives

    1<=|Res(F,G)| <= 2^((2c-1)uB+(c-1)/2) c^(c/2).      (3)

As in TwoSplitRepeat.md, Q>2^(bS+D-1) and q<r_den 2^D imply g r_den>2^(bS-1). Combine (2),(3), B<(1+lambda)S, r_den<2^((1+lambda)S):

    b < (1+lambda)((2c-1)u+1)
        + [(c-1)/2+(c/2)log2(c)+1]/S.                  (4)

Since S>=3c and u<=c-1, this is a completely effective bound depending only on c, provided the resultant does not vanish. Notably p, which may have been arbitrarily large, disappeared from the polynomial coefficients.

## 3. Nonzero resultant for gcd(c,s,B)=1

Every root of F has modulus rho=(3^(us)/2^(uB))^(1/c)>0. If F had a rational proper factor of degree d, 0<d<c, its nonzero constant term divided by its leading coefficient would have absolute value rho^d, hence rho^d would be rational. The 2- and 3-adic valuations then force c|duB and c|dus. If gcd(c,s,B)=1, using gcd(c,u)=1 these force c|d, contradiction. So F is irreducible over Q in this case. Since deg G=c-1, the resultant is nonzero.

This argument holds for composite c too under the stated gcd hypothesis.

## 4. Every resonance is impossible for prime c

If c is prime, the preceding paragraph leaves only c|s and c|B. In that case rho=3^(us/c)/2^(uB/c) is rational. The factorization of F over Q consists of the linear root rho and the irreducible degree-(c-1) polynomial proportional to

    Phi(x)=sum_(j=0)^(c-1) rho^(c-1-j) x^j.

Irreducibility follows from the usual prime cyclotomic polynomial after rational scaling (the translate by 1 satisfies Eisenstein at c). Since G has strictly positive coefficients, it does not vanish at rho. If the resultant were zero, G would have to be a constant multiple of Phi, so g_(j+1)/g_j=rho^-1 for j=0,...,c-2.

By the coefficient formula, this is

    T_i K_(i+u)/(K_i R'_(i+u))=rho^-1.

The missing last cyclic ratio also holds because the product over all c ratios is prod T_i/prod R'_i=rho^-c. Write L_i^*=C_i/3^s_i, so K_i=R'_i L_i^*. Then for every phase,

    (T_i/R'_i) (L_(i+u)^*/L_i^*)=rho^-1.              (5)

Both L_i^* are 2-adic units because C_i is odd. The 2-adic valuation of (5) gives B_(i,u)=uB/c for every i. Taking differences of consecutive windows gives B_(i+u)=B_i. Because gcd(u,c)=1, all B_i equal B/c.

The remaining relation in (5) is L_(i+u)^*/L_i^*=3^(s_(i,u)-us/c). Choose integer cyclic potentials t_i with t_(i+1)-t_i=s_i-s/c (their full sum is zero). The exponent on the right is t_(i+u)-t_i. Again gcd(u,c)=1 implies L_i^*/3^t_i is constant. Equivalently for some positive rational K independent of phase,

    C_i=K 3^t_(i+1),
    R_i=3^(s/c+t_(i+1)-t_i).

Let z_(i,j) be the jth sorted slope at block phase i and define w_(i,j)=z_(i,j)/3^t_i. Since all high counts are h*, the high bit epsilon_j depends only on j and is the same at every phase. The preceding identities conjugate every block map to the same scaled-index map:

    w_(i+1,j+h*)=(3^(s/c) w_(i,j)+K)/2^(B/c+epsilon_j).

The multiplier is strictly below one (prod R_i<2^B). After b steps the sorted index j returns to itself and the block phase advances by u. This b-step map is a single affine contraction f_j independent of the starting block phase. Therefore w_(i+u,j)=f_j(w_(i,j)), and after c such iterations w_(i,j) is a fixed point of f_j^c. The latter has the same unique fixed point as f_j. Thus all phases have the same w_(i,j) for each index j.

It follows that z_(i,j)/z_(i',j)=3^(t_i-t_i'). All slopes lie strictly in (1/2,1), and the only integral power of 3 in their possible ratio interval (1/2,2) is 1. Hence all t_i are equal; all s_i, B_i, C_i are equal as well.

By the [normalized affine-word injectivity](TwoSplitRepeat.md), each feasible low block word is uniquely recovered from (s_i,B_i,C_i): its first exponent is v2(C_i-3^s_i) unless it is the last token, and the strict-band exponent intervals determine a,delta uniquely. Consequently the c low block words are identical. In particular the concatenated valuation word is c repeats of a shorter word, contrary to its primitivity. This excludes the zero-resultant resonance. The proof does not assume generic coefficients or a nonvanishing numerical determinant.

For prime c, (4) therefore holds unconditionally within the equal-high-count split family.

## 5. Explicit three-split consequence and general use

For c=3, gcd(b,3)=1 and u=1 or 2. S>=9. Use lambda<.585 and log2(3)<1.585 in (4). The additive term is strictly less than (1+1.5*1.585+1)/9 = 4.3775/9. If u=1 the leading bound is 1.585*6=9.51, so b<10 and b=1 mod 3 gives b<=7. If u=2 it is 1.585*11=17.435, so b<18 and b=2 mod 3 gives b<=17. Both are uniform in all remaining word data. The c=2 case is weaker than TwoSplitRepeat.md, which also handles unequal high counts and gives b<=4.

For an arbitrary equal-count prime c, use (4) with u=b mod c or with u<=c-1 for an unconditional explicit O(c^2) bound. For composite c the nonzero-resultant proof works whenever gcd(c,s,B)=1; the remaining composite cyclotomic resonances and unequal high counts are not addressed. Concrete candidate filtering can use the exact determinant and g divisibility in (2), alongside the length-free order gcd sieve and third-coordinate denominator conditions.

This is elementary paper arithmetic over the established source-to-rational periodic rigidity and cyclic gap construction. It has not been Lean-formalized, does not exclude arbitrary aperiodic trajectories, and changes no source-certified root cutoff or global Cover count.
