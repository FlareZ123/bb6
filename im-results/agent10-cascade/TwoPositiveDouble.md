# Two positive valuation phases cannot repeat twice

**Theorem (paper proof with exact integer exhaustion, 3 December 2026).** If a successful infinite periodic full-token itinerary of #746 has precisely two positive valuations in its primitive valuation word, then the full token period equals the primitive valuation period (b=1). Both valuations and both intervening zero-run lengths are arbitrary. This combines the new b=2 exclusion below with the b>=3 exclusion in [TwoPositiveRepeat.md](TwoPositiveRepeat.md). The b=1 case with unequal zero runs is still open; equal zero runs are excluded by [TwoPositiveEqualZeros.md](TwoPositiveEqualZeros.md). In particular this is not a blank-root decision or Cover.

The new ingredient is the *third* affine coordinate gamma. [OneSplitRepeat.md](OneSplitRepeat.md) generalizes the gamma difference to arbitrary repetition b and any primitive valuation word with exactly one actual split phase, and excludes b>=3 uniformly in the entire word. Previously only the slope denominator q and the second-coordinate denominator r had been used for these aggregate restrictions. For a double repetition with one split phase the two gamma values differ by P beta/(P+R), giving an exact new divisibility condition at every prime of P+R. The result also uses a stronger q lower bound from the two-slope geometry and an effective two-logarithm bound, reduced by a certified rational approximant to an exact 197,998-case computation.

## 1. Exactly one split phase

Use the periodic rigidity notation of [PeriodicRigidity.md](PeriodicRigidity.md) and [PeriodicBetaSearch.md](PeriodicBetaSearch.md):

    x=alpha_i 2^k+beta_i k+gamma_i,  z_i=alpha_i/16.
    q=den(z_i), r=den(beta_i/2),
    q | Q, q | H^2, q/gcd(q,H)=r/gcd(r,D).

Here q>1 is common to all phases and coprime to 6. The beta recurrence is y'=3^a(y+1)/2^(a+1), where y=beta/2. Gamma is the constant coefficient of the exact affine particular solution, not an asymptotic approximation.

Suppose b=2. At each of the two positive valuation phases there are two distinct slope states in (1/2,1). The phase map acts by cyclic rotation of their order, with the larger increment on the high group. Exactly one of the two positive phases splits these two states: if neither or both split, the permutation after one primitive valuation period is the identity, contrary to b=2 primitivity. Zero tokens have delta=0.

Start at the phase just after the split positive token, so the half word is (0^m,u,0^n,v) with uniform positive phase u and split positive phase v. Put s=u+v, Z=m+n, L0=Z+2, and

    P=2^(s+L0), R=3^s, H=2^D-1, Q=P^2 2^D-R^2.

All tokens of the two halves coincide, including their increments, except the final split token's increment; the smaller half increment is d, the larger is d+1, and D=2d+1. Thus D is odd. The exact x map for both halves is identical (the final increment affects only the next level):

    P x' = R x + K 2^k + 2U k + W.

K,U,W are fixed integers, U>0, and y'= (R y+U)/P. The common beta value at the chosen phase is beta=2U/(P-R). P-R is a nonzero odd integer coprime to 3. Let x_l(k) and x_h(k) denote the two affine particular solutions at the chosen phase, sorted by slope z_l<z_h; the low slope maps to the high slope with increment d, and vice versa with d+1.

The exact constant coefficient equations are

    P gamma_h = R gamma_l + W - P beta d,
    P gamma_l = R gamma_h + W - P beta (d+1).

Subtract to obtain

    gamma_h-gamma_l = P beta/(P+R).                      (1)

Since an actual infinite periodic integer trajectory evaluates each affine particular solution at integer levels k and integer x, each gamma denominator divides lcm(q,r). In fact alpha=16z has denominator q and beta has denominator r (both denominators odd). Now gcd(P+R,P-R)=1 (both are odd and P,R coprime). At primes dividing P+R, the beta denominator r has no support, and the denominator of the right side of (1) is precisely (P+R)/gcd(P+R,U). It therefore divides q. By q/gcd(q,H)=r/gcd(r,D), its prime powers divide H. We already have r=|P-R|/gcd(|P-R|,U) dividing D H. The two denominator factors are coprime. Multiplying gives the crucial stronger condition

    |P^2-R^2| / G | D H,       G=gcd(|P^2-R^2|,U).        (2)

This argument concerns hypothetical infinite exact integer itineraries; merely having a rational ideal cycle is not enough. It is an additional necessary condition, not an independent sufficient certificate.

## 2. Bound the third-coordinate cancellation uniformly

Write C1=2^(m+1)-1, C2=2^(n+1)-1,
P1=2^(u+m+1), P2=2^(v+n+1), R1=3^u, R2=3^v.
Grouping the two positive phases in the beta recurrence gives

    U=R2 J, J=R1 C1+P1 C2.

As |P^2-R^2| is coprime to 3, G divides J. Directly,

    G <= J < 8*3^u*2^Z.                                 (3)

Let Gminus=gcd(|P-R|,J), Gplus=gcd(P+R,J); they are coprime and their product is G. Multiply J by P2 and reduce modulo the respective factors. As R1 is a unit, we obtain

    Gminus | P2 C1+R2 C2,
    Gplus  | P2 C1-R2 C2.

The latter integer is nonzero by parity. Consequently G divides the absolute difference of the squares (P2 C1)^2 and (R2 C2)^2. Both terms before squaring are strictly less than 3^v 2^(Z+2), so

    G < 3^(2v) 2^(2Z+4).

Together with the square of (3) this yields

    G^3 < 3^(2s) 2^(4Z+10).                             (4)

No lower bound on either valuation or upper bound on the zero runs is assumed.

## 3. Effective cutoff on the total primitive valuation

Put lambda=log2(3/2), M=max(P,R), eta=|P-R|/M>0.
As in [TwoPositiveRepeat.md](TwoPositiveRepeat.md),

    2 lambda s < D < 2 lambda s+4,  D<=2s,
    A+(b-1)L0<3D  implies  L0<4s.

Equation (2) and H<2^D give

    M^2 eta <= |P^2-R^2| <= G D H
              < G (2s) 2^(2 lambda s+4).

Cube and use (4):

    M^6 eta^3 < 3^(2s) 2^(4Z+10) (2s)^3 2^(6 lambda s+12).

The normalization by M eliminates the zero count. If M=R, then 2^(4Z)<=3^(4s)/2^(4s+8). If M=P, then 2^(2Z)>=3^(2s)/2^(2s+4). In either case,

    2^(6s) M^6 /(3^(8s) 2^(4Z)) >= 2^(10s+8)/3^(6s).

Therefore every hypothetical b=2 period satisfies

    (1024/729)^s eta^3 < 2^17 s^3.                       (5)

This is the uniform exponential margin. To handle P and R very close, use Matveev's real product-minus-one bound for the rational bases 2 and 3, with exponents s+L0 and -s (or both signs reversed), so B<5s. See Theorem 2.1 of [this JNT article](https://doi.org/10.1016/j.jnt.2020.05.005) for the explicit formulation of Matveev's theorem. Since P!=R, the form eta is nonzero. Its constant for two rational logarithms is 1.4*30^5*2^4.5*ln(2)*ln(3)<10^9, giving

    eta > exp(-10^9(1+ln(5s))).

Taking logs in (5), using ln(1024/729)>0.3, immediately yields s<10^16: at s=10^16 the left linear lower bound 0.3s exceeds 17ln2+3ln s+3*10^9(1+ln(5s)), and the latter divided by s decreases thereafter.

Now use a single certified approximant to alpha=log2(3):

    p=206745572560704147, q0=130441933147714940,
    gcd(p,q0)=1, q0>10^16,
    2*10^16*|q0 alpha-p|<1.

The exact interval certificate is included in [two_positive_double.mjs](two_positive_double.mjs), using the positive log series and error bound in [NearMaxDirectFatal.md](NearMaxDirectFatal.md). For any integer N, 0<s<10^16 implies sp-N q0 is a nonzero integer, hence |s alpha-N|>1/(2q0). Take N=s+L0. Since eta=1-2^(-|s alpha-N|) and 1-2^(-t)>=min(t/2,1/2) for t>=0 (concavity on [0,1]), eta>1/(4q0)>2^-59. By (5),

    1024^s < 729^s 2^194 s^3.

At s=512 the reverse weak inequality holds, and 1024*512^3>729*513^3 propagates the reverse inequality for all s>=512 by the monotone ratio (1+1/s)^3. These two integer checks are also in the script. Thus **s<512** uniformly, with no numerical search involving the Matveev-scale exponent.

## 4. A stronger q lower bound from the two-state slope cycle

For the common half map, with smaller increment d, put B=s+L0+d. It acts on the two slopes as

    z_h=(R z_l+C)/2^B,
    z_l=(R z_h+C)/2^(B+1)

for the same constant C (the last increment is the sole difference). Subtract:

    2 z_l-z_h = R (z_h-z_l)/2^B.

Using the common denominator q and writing z_l=n_l/q, z_h=n_h/q, we have 2^B | n_h-n_l since R is odd. This difference is positive and less than q/2. Thus

    2^(B+1) < q <= gcd(Q,H^2).                           (6)

Since q<2^(2D) and D=2d+1, necessarily Z<=3d-s-2. This removes any independent zero-run search.

## 5. Exact exhaustive aggregate check

For s=2,...,511, take D among the four integers starting at floor(log2(3^(2s)))-2s+1 (the exact range from section 3), retain odd D<=2s, put d=(D-1)/2, and take Z=0,...,3d-s-2, skipping an empty range. For each aggregate compute

    B=s+Z+2+d, Q=2^(2(s+Z+2)+D)-3^(2s),
    cap=gcd(Q,(2^D-1)^2).

There are exactly 197,998 aggregates, and **none** has cap>2^(B+1). The census uses only integer powers, bit length, and Euclidean gcd. This is stronger than needed: the explicit r and gamma congruence filters are not needed inside the bounded range. All surviving cases have already been excluded by (6).

Reproduction: node two_positive_double.mjs. The script certifies the log interval, the two cutoff comparisons and the aggregate census. Expected output is [two_positive_double.json](two_positive_double.json). The analytic estimate and source-coordinate reduction are paper-level; no Lean acceptance is claimed. No all-time authentic-root conclusion follows. The remaining sparse family has b=1 with unequal zero runs, to which the gamma-difference argument does not apply. Equal zero runs are excluded separately in TwoPositiveEqualZeros.md.
