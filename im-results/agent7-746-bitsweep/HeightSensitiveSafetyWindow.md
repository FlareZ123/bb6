# Effective height-sensitive safety windows after near-maximal odd exits (#746)

**Status.** New paper theorem for the exact reset equations of the literal
`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`, using Bugeaud–Laurent's
published two-logarithm p-adic bound at **both 2 and 3**. Not a Lean theorem
or a blank-root decision. It strengthens the gap range of Agent10's
[HighValuationSafetyWindow](../agent10-cascade/HighValuationSafetyWindow.md):
there is an effective growing post-high-valuation safety window for
**every sublinear gap**, including e.g. g = J/log log J, which the earlier
E log²(J) envelope criterion does not cover. For polynomial gaps the
earlier Yu/Matveev estimate can be stronger in window length. No change
to the original-source 50,000 cutoff or the global roster.

## 1. The quantitative theorem

At a genuine odd exit of source level J, write t for its parameter
valuation, g=J-t, T=t+1, and d for its positive odd parameter part.
The exact source band gives 0≤g≤J and

    6*2^g+1 ≤ d ≤ 8*2^g-1,
    x0=d*3^T.

Let K be the child level and set
E0=max(g+3,ceil(10 log2(J+2))). For g≤J/2 and sufficiently large J,
J<K≤3J and J/2≤T≤2J. Define for E≤J

    L(E)=11+ln(J/E),
    F(E)=ceil(10^8 E L(E)^4).

If E_i is defined by E_(i+1)=F(E_i), and E_(r+1)≤J/10,
then the child and every subsequent entry through r level exits
are nonfatal, allowing arbitrary intervening same-level resets and
either kind of level exit. In fact the final adjacent even-fatal
tail from each of these entries is also excluded. The criterion uses
only the initial gap, not the subsequent valuations.

Consequently, for every fixed 0<epsilon<1/4 and any family with
g=o(J), let u=ln(J/E0), so u→∞. All sufficiently large members
of the family have a safe window of at least

    floor((1/4-epsilon)*u/ln(u))

level exits after the high-valuation child. All thresholds in the
finite-envelope criterion are explicit. The large-u threshold in the
asymptotic statement is effective by its displayed elementary
inequalities. This includes g=J/log log J, where u is only of order
log log log J. It gives an actual growing window, not merely a
fixed-depth non-effective exclusion.

## 2. Uniform two-prime height-sensitive valuation lemma

Use the Bugeaud–Laurent Corollary 1 form stated as Lemma 2.6 in
[On a problem of Pillai involving S-units and Lucas numbers](https://doi.org/10.1007/s10998-025-00649-x),
including its preceding definition of adjusted height. For two
multiplicatively independent rational p-adic units a,b, positive
exponents n,1, local degree 1 and residue-order parameter at most p-1,

    v_p(a^n*b-1)
      ≤ 24*p*g0/((p-1)*(ln p)^4) * H1*H2 *
          max(ln(n/H2+1/H1)+ln ln p+0.4,10,10 ln p)^2,

with Hi≥max(h(base_i),ln p). The symbol g0 here is the residue
order, not the valuation gap. In particular this theorem applies
to signed rational b and does not require positive real logarithms.

**Lemma.** Let (p,a)=(2,3) or (3,2), J≥2,
ceil(log2(J+2))≤s≤J, 1≤n≤3J, and P,Q be integers of absolute
value ≤2^s with Z=P*a^n-Q nonzero. Then

    v_p(Z) ≤ V_J(s) := 1000*s*(11+ln(J/s))^2.           (V)

If a coefficient is zero, or the p-valuations of the two nonzero
coefficients differ, the bound is immediate (≤s). Otherwise factor
their common p-power p^z with z≤s. The remaining coefficients P',Q'
are units. The rational b=P'/Q' has height ≤s ln 2 and

    v_p(Z)=z+v_p(a^n*b-1).

In the independent case take H1=ln 3 and H2=2s. The prefactor
24*p*g0*H1/((p-1)*(ln p)^4) is <240 for either p (use
0.69<ln 2<0.7 and 1<ln 3<1.1). Since 1/H1<1,
n/H2+1/H1≤1+1.5J/s. The maximum in the theorem is at most
11+ln(J/s), using J/s≥1 and ln ln p+0.4<0.5. Hence the bound,
including z, is <1000*s*(11+ln(J/s))².

In the dependent case rational prime factorization gives b=±a^j
for an integer j with |j|≤s. Since Z is nonzero, the expression
±a^(n+j)-1 is nonzero. If n+j=0 its valuation is at most 1.
Otherwise multiply by a p-unit power to reduce negative exponents,
then use the elementary lifting-the-exponent formulas for
3^m±1 at 2 and 2^m±1 at 3. The valuation is ≤2+log2(4J)≤s+4.
Together with z≤s this is bounded by V_J(s). Thus no dependence
exception is omitted. This argument also treats negative Q.

The point is the normalized bound V_J(s)/J→0 whenever s/J→0,
rather than the usual loss s*log(J). The dependence of the
two-logarithm exponent factor on the *height of the other base*
is indispensable.

## 3. Exact forward representation and deficit

Retain T,K as fixed exponents. At any entry x of level k maintain
the same representation as the earlier ternary-regime argument:

    2^H*x=A*3^T+B*2^K+C,                             (I)
    K≤k≤K+E, 0≤H≤E,
    A positive odd, B,C nonnegative,
    max(A,B,C)≤2^E.

Initially (A,B,C,H)=(d,0,0,0). Assume E≥E0 and F(E)≤J/10.
Then k≤4J, v=2k+5≤2^E and E≤J/10.
Put Q0=2^(k+4)+v and let L=L(E). The positive deficit is

    2^H*(Q0-x) =
      [2^(H+k+4-K)-B]*2^K + U - A*3^T,
    U=2^H*v-C.

Here |U|≤2^(2E+1), and U-A*3^T≠0 because T≥J/2 and
E≤J/10 (A≥1). Apply (V) at p=2 with s=3E; its valuation
is at most

    D1=3000 E L².

The hypotheses s≤J and D1<K follow from F(E)≤J/10.
Thus the 2^K term cannot affect this valuation, and

    H+v2(Q0-x)≤D1.                                  (D)

For a genuine odd exit after m same-level resets, the exact source
deficit is Q0-x=2^w Dodd, w=m+1, Dodd positive odd, so w≤D1.
For an even exit after m same-level resets, put n=m+1. The exact
even recurrence gives Q0-y=(Q0-x)/2^n; this is a positive
even integer (both Q0 and y are odd), so H+n≤D1.
In particular arbitrary same-level depth is allowed; none is
silently bounded before this argument.

## 4. Envelope propagation

For an odd exit the exact source relation is

    2^(w+t+1)*d=x+(2^w-1)*Q0,
    y=3^(t+1)*d, d positive odd,

where t now denotes this exit's valuation, not the initial t.
Multiplying the first identity by 2^H yields

    2^(H+w+t+1)*d =
      A*3^T + [B+(2^w-1)*2^(H+k+4-K)]*2^K + U2,
    U2=C+(2^w-1)*2^H*v > 0.

Since U2≤2^(w+2E+1), use (V) at p=2 with s=w+3E.
This s is ≥E, ≤D1+3E≤J, so its valuation is at most

    1000*(D1+3E)*L² ≤ D2 := 4,000,000 E L^4 < K.

The positive sum A*3^T+U2 is nonzero. The dyadic summand
cannot change this valuation. As d is odd, H+w+t+1≤D2.
The new representation (I) has

    H'=H+w+t+1,
    A'=3^(t+1)*A,
    B'=3^(t+1)*[B+(2^w-1)*2^(H+k+4-K)],
    C'=3^(t+1)*[C+(2^w-1)*2^H*v].

All parity/sign conditions persist. The logarithms of the positive
coefficients are at most 3D2+2E+5; H'≤D2, and the child
level k'≤k+t+2 gives k'-K≤E+D2+2. Hence E'=F(E) is a
valid envelope.

For an even exit the exact equation is
2^n*y=x+(2^n-1)*Q0, with k'=k+1. Set

    H'=H+n, A'=A,
    B'=B+(2^n-1)*2^(H+k+4-K),
    C'=C+(2^n-1)*2^H*v.

Now H+n≤D1 by (D), and the logarithmic coefficients are
bounded by D1+2E+5. The same F(E) works for either exit.

## 5. Fatal exclusions using the other prime

This is the crucial change from a real logarithmic-form bound:
apply (V) at p=3 to the *right-hand side* of the fatal equation.
It has a high ternary valuation because of the fixed 3^T.

Direct fatality at level k would require
x=2^(k+3)-(2k+3). Substituting (I),

    A*3^T=D*2^K-U,
    D=2^(H+k+3-K)-B>0,
    U=C+2^H*(2k+3)>0.

Positivity of D follows from the equality. Both coefficients
are ≤2^(5E); s=5E≤J. Applying (V) with n=K≤3J gives
T≤v3(A*3^T)≤5000 E L²<J/2, contrary to T≥J/2.

Final adjacent even fatality, with any same-level run preceding it,
requires the exact F2 equation x+2^w*v=Q0, w≥2.
Here w=v2(Q0-x)≤D1 by (D), since v odd. Rearrangement gives

    A*3^T=D*2^K-U2,
    D=2^(H+k+4-K)-B>0,
    U2=C+(2^w-1)*2^H*v>0.

Use s=w+4E≤D1+4E≤J, which bounds both coefficients.
Then (V) at p=3 gives

    T≤1000*(D1+4E)*L²≤D2<J/2,

again a contradiction. This proof automatically allows equal
positive 3-valuations of the coefficients, exact dependence,
and negative coefficient ratios in the valuation lemma.
It never requires real cancellation to be nonzero; the displayed
integer is A*3^T>0.

Direct fatality during a same-level even run cannot arise from a
nonfatal entry because each such reset increases x and the
unique fatal coordinate of that level is its lower endpoint.
Thus the envelope excludes every relevant fatal route before
the next level exit. Induction using section 4 proves the
finite-envelope statement for all r with E_(r+1)≤J/10.

## 6. Growing window and relationship to earlier bounds

For any sublinear initial gap, E0/J→0 and u=ln(J/E0)→∞.
As long as E_i≤J, E_i is increasing and L(E_i)≤11+u, so

    E_(r+1)/J ≤ exp(-u)*[2*10^8*(11+u)^4]^(r+1).

The upper bound also proves that all earlier E_i≤J by induction,
whenever it is ≤1/10. Taking
r=floor((1/4-epsilon)*u/ln u) makes the logarithm of the
right-hand side (-4 epsilon+o(1))*u, tending to minus infinity.
The threshold can be found by elementary explicit inequalities.

This complements, not supersedes, Agent10's effective
Yu/Matveev window of order (1/2-epsilon)*ln J/ln ln J
for g=O(log J) and (1-theta)/2 for g≤J^theta. The new
height-sensitive estimate is most useful when g/J→0 slowly,
where the older E log²(J) control fails. It also provides an
explicit finite constant criterion for any fixed J and g,
though the constants are too conservative for small J.

Neither result proves that a high-valuation event occurs in
the authentic orbit, or that successive windows cover all future
level entries. The remaining BB(6) problem is not decided.
