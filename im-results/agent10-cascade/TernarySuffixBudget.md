# Aggregate ternary precision budget after any high-valuation exit (#746)

**Status:** exact mixed-exit arithmetic and original-source bridge in [TernarySuffixBudget.lean](TernarySuffixBudget.lean) and [TernarySuffixSource.lean](TernarySuffixSource.lean); the targeted pinned Lean 4.36.0-rc2 [CI run 46330628623](https://github.com/FlareZ123/bb6/actions/runs/46330628623) succeeded with the arithmetic-only step skipped and the seven-declaration mixed-source standard-axiom gate passing. The source adapter blob at run head `53fdd6337fef432f153da54fd635c2dbe242a478` is `5c4385214e58d62bbe0201607789d0eda2576a6a`. The p-adic and Subspace Theorem arguments below are paper mathematics, not Lean theorems. The strongest new theorem excludes any next even level exit (fatal or not) at sublinear prior cost after an arbitrary fixed fractional ternary-valuation entry. The new source band declaration `source_ternary_even_exit_deficit_band` passed [CI 46359049292](https://github.com/FlareZ123/bb6/actions/runs/46359049292) at commit `cd2a425a7cec0541de5efd5aa006d0a7c57759ba` (all eight source declarations). See [QuantitativeExitSeparation.md](QuantitativeExitSeparation.md) for the stronger asymptotic cost constant and combined depth/valuation inequality. No authentic blank-root decision or new Cover.

## Stronger exit-separation theorem: the next even exit need not be fatal

The prior fatal-suffix result actually excludes **every** even level exit after a cheap suffix of a high-ternary-valuation entry. This is a restriction on the successful orbit, not just on a hypothetical halting endpoint.

**Theorem.** For each fixed eta>0 there are delta>0 and K0 such that, for every genuine level-K entry x0 with v3(x0)>=eta K and K>=K0, if a finite chain of completed successful level exits has aggregate cost H=N+S and its next level exit is even, then H>=delta K. The depth of that next even exit is uncharged. The original direct-fatal obstruction also holds. In particular, the first even level exit after an odd exit with t>=eta J requires linear prior successful cost and must be preceded by at least one odd level exit, for sufficiently large J. All statements are conditional on the starting high-valuation event, not claims that the authentic orbit contains one.

### Exact even-entry band and three-term compression

Let x be the entry at level k, let z be the coordinate after m same-level resets, and let y=(Q(k)+z)/2 be the next even level exit, of level k+1. Put n=m+1 and q=Q(k)-y. The source entry band is G(k)<=z<G(k+1), where G(k+1)=2^(k+4)-v(k); the child satisfies y>=G(k+1). Consequently

    v(k)<q<=2v(k),    q positive even,
    x+2^n q=Q(k).                                      (E1)

The first inequality follows from Q(k)-z>2v(k); the second from Q(k)-y<=2v(k). Thus q is small for *every* genuine even level exit, not merely the fatal one (which has q=2v(k)). In particular 2^n q<Q(k), so n=O(k). This is an exact source consequence of the accepted even-exit equation and first-failure band, with no simulation or bound on m.

Substitute (E1) in the previously accepted aggregate envelope (B), writing H=N+S, M=T+S, x0=d*3^T and v=v(k):

    d*3^M = D*2^K - q*2^(H+n) + U,
    D=2^(H+k+4-K)-B,     U=2^H*v-C.                     (E2)

Here 0<D<=2^(H+k+4-K), since
D*2^K=d*3^M+C+2^H*(2^n*q-v)>0. If H=o(K), k=K+o(K), the coefficients D,q,U have logarithmic size o(K), and the exponents are O(K), independently of n. The nonzero left side has v3>=eta K. The same fixed-three-term sparse dyadic lemma (S) contradicts this. The sequential criterion yields uniform delta,K0. This argument handles even exits whose child is perfectly nonfatal.

### Effective near-maximal initial valuation case

The same explicit bound (L2) below holds for an arbitrary next even level exit, with no charge for n. With E,F,J as in (L2), suppose J>5,000,000 E F^4. Its proof already bounds the nonzero difference U-d*3^M by v2(U-d*3^M)<=A=2000 E F²<K. By (E2), H+n+v2(q)<=A, hence n<=A. Rewrite (E2) as d*3^M=D*2^K-U2 with U2=C+2^H*(2^n*q-v)>0. Since q<=2v<16J+32 under the assumed small-cost inequalities, U2<=2^(2H+ell+n+1). Both coefficients are <=2^(2E+n), and 2E+n<=2E+A<J. The same p=3 application of (V) yields J/2<=T<=1000(2E+n)F²<2,500,000 E F^4<J/2. This proves the claimed effective extension; no new logarithmic-form constant is needed.

### Two other large events excluded before the budget is spent

There is also a useful non-effective separation from near-maximal *successful odd exits*. With the same high-valuation start and H=o(K), let the next exit be odd at level k after m same-level resets, n=m+1, valuation t and odd parameter d1. Neither n=k-o(K) nor t=k-o(K) can occur on an unbounded sequence. In fact:

* For n near k, put q=(Q(k)-x)/2^n. The exact same-level deficit formula makes q a positive odd integer, and log2 q<=k+5-n=o(K). Identity (E2) still holds (q need not be <=2v); D is bounded in absolute value by 2^(2H+5) for sufficiently large K, using B*2^K<=2^H*x<2^H*Q(k) and v<2^K. The three-term lemma again contradicts v3(d*3^M)>=eta K.
* For t near k, the strict source band gives d1<2^(k-t+3), so d1 has subexponential height. The exact odd equation 2^(n+t+1)*d1=x+(2^n-1)*Q(k) yields

      d*3^M = D*2^K + d1*2^(H+n+t+1)
               - 2^(H+n+k+4) - v*2^(H+n) + U.

  There are only five dyadic terms, with subexponential coefficients and O(K) exponents even if n is large. Applying (S) with five terms gives the contradiction.

Equivalently, there are positive eta-dependent constants c,K1 such that if H<=cK and K>=K1, every next successful odd exit has n<=(1-c)k and t<=(1-c)k (reduce c if necessary). This does not bound general intermediate n or t by o(K).

### Fixed-number-of-odd-exits corollary without a cost assumption

Before an arbitrary even level exit, the preceding entry x=Q(k)-2^n q has a three-term dyadic representation with O(k) exponents and O(log k)-height coefficients by (E1). Therefore v3(x)=o(k) uniformly by (S). The backward induction of [SublinearFatalValuations.md](SublinearFatalValuations.md#3-induction-backwards-through-an-arbitrary-fixed-number-of-odd-exits) applies with this new terminal base, not only the fatal F1/F2 bases. For every fixed r, the last r odd exits before **any** sufficiently high even level exit must all have t=o(their source level), uniformly; at most one intervening even level exit occurs between consecutive odd exits at high levels by the accepted no-consecutive-even theorem. In particular any fixed positive fractional high-valuation odd exit forces an unbounded number of subsequent odd level exits before the next even exit, regardless of the cost of those exits.

These necessary conditions change the structure of the remaining root problem: high ternary precision cannot be cheaply refreshed by an even entry, and cannot be immediately followed by another near-maximal odd valuation. They do not prove a global upper bound on the cost or guarantee any high-valuation events on the authentic root. The analytic assertions are paper arguments; the extended exact source lemma passed the eight-declaration acceptance check in CI 46359049292.

## Main theorem: arbitrary positive fractional ternary valuation

Let K≥2 and let x0=2h0+5 be any genuine level-K entry of the exact #746 reset process, not necessarily the child of an odd exit. Let T=v3(x0). Follow an arbitrary finite chain of completed successful level exits, odd or even, with exact total H=N+S as defined below. If the final entry is directly fatal or its next level exit is even and fatal, with arbitrary same-level reset depth not charged to H, then:

**For every fixed eta>0 there exist delta(eta)>0 and K0(eta) such that T≥eta K and K≥K0(eta) imply H≥delta(eta) K.**

No restriction on the number of successful exits, the incoming valuation gap, or the final even depth is needed. This is non-effective for the uncharged final-even case. In particular an initial odd reset at source level J with t≥eta J cannot reach either fatal shape at any aggregate cost o(J), even through a growing number of mixed exits. This replaces the fixed-number-of-exits scope of [SublinearFatalValuations.md](SublinearFatalValuations.md) by an aggregate-cost condition. For the smaller near-maximal-gap domain, the explicit bounds (L1), (L2) below remain useful.

### Exact compression into three dyadic monomials

Factor x0=d 3^T with d a positive 3-adic unit. By the existing exact envelope (B), valid for an arbitrary starting coordinate and any chain,

    2^H x = x0 3^S + B 2^K + C,
    K≤k≤K+H,    0≤C≤3^S 2^N v(k),    v(k)=2k+5.

In a directly fatal state, x+2k+3=2^(k+3), so

    x0 3^S = D 2^K-U,
    0<D≤2^(H+k+3-K),    U=C+2^H(2k+3)>0.

For a final adjacent even fatal exit, the exact equation is x+2^w v(k)=Q(k), w≥2. It gives instead

    x0 3^S = D 2^K-v(k) 2^(H+w)+U,
    D=2^(H+k+4-K)-B>0,   U=2^H v(k)-C,
    0<D≤2^(H+k+4-K).

The strict positivity of D follows by moving the positive x0 3^S and the positive term C+2^H(2^w-1)v(k) to its left. Unlike a backwards expansion that grows by four monomials per exit, the forward aggregate envelope leaves **at most three terms** at either terminal shape, independently of the length of the path.

Suppose towards contradiction there is a family with K→∞, T≥eta K and H=o(K). Then k=K+o(K), log(max(2,D))=O(H+1)=o(K), and log(max(2,|U|))=O(H+log K)=o(K). Also v(k)=O(K). From the final-even deficit equation, 2^w v(k)≤Q(k)<2^(k+5) for k≥2, hence w<k+5. All dyadic exponents in either displayed identity are O(K). The positive left side has ternary valuation exactly T+S≥eta K. But the sparse dyadic sum lemma (S) of [SublinearFatalValuations.md](SublinearFatalValuations.md#1-sparse-dyadic-sum-lemma), the fixed-three-term consequence of the rational p-adic Subspace Theorem, forces that valuation to be o(K). This contradiction proves the theorem, including uncharged final even tails. Uniform delta,K0 exist by the sequential criterion: otherwise take a counterexample at K≥j with H/K<1/j for each j.

For an initial genuine odd reset, source_odd_suffix_envelope supplies J<K≤J+t+2 and t≤J. Thus t≥eta J implies v3(x0)≥t+1≥(eta/3)K for J≥2, and H=Ω(K)=Ω(J). The argument is independent of how many later odd exits occur and does not require t/J→1.

### Effective two-term refinement and charged final-even refinement

Put ell=ceil(log2(16K+32)), s=2H+ell+1, and V_K(z)=1000 z (11+ln(K/z))² for ceil(log2(K+2))≤z≤K, using Agent 7's height-sensitive two-prime valuation lemma (V) cited below. If s≤K, the direct identity above has |D|,|U|≤2^s because k≤K+H≤3K/2 and C≤2^(2H+ell). Its nonzero difference therefore gives the explicit bound

    T+S ≤ V_K(s).                                      (A1)

This does not require d to have small height. If the final-even depth is charged, the other exact identity is x0 3^S=D 2^K-[C+2^H(2^w-1)v(k)]. Its two coefficients are bounded by 2^(s+w), so whenever s+w≤K we get

    T+S ≤ V_K(s+w).                                    (A2)

Both are effective linear-budget exclusions for T≥eta K, since r(11+ln(1/r))²→0 as r→0. (A2) by itself charges w; the three-term non-effective argument above removes that charge entirely without assuming anything about the height of d. For a near-maximal initial valuation gap, the two-prime argument below also removes the charge effectively.

### Mathematical and source scope

The already accepted source adapter constructs the exact aggregate envelope after an arbitrary genuine odd exit and transports both fatal terminal shapes. For an arbitrary starting level entry the same envelope follows directly from `source_ternary_chain` and `chain_envelope` after factoring x0. The new asymptotic conclusion uses an external Subspace Theorem and is not kernel checked; the effective refinements use the externally derived (V). The actual root could have only low ternary valuations, or spend linear cost between high-valuation entries and a fatality. Thus no all-time root decision follows.

## Explicit theorem: linear aggregate-cost obstruction

Keep the original literal, coordinates, initial exit and successful mixed suffix of the theorem below, with
`E = g+H+ceil(log2(16J+32))+10`.
For every J≥2 and E≤J, let F=11+ln(J/E). Then a directly fatal final entry requires

    J ≤ 4000 E F².                                      (L1)

A final adjacent even fatal exit, allowing arbitrarily many preceding same-level resets not charged to H, requires

    J ≤ 5,000,000 E F⁴.                                 (L2)

In particular, **if the initial gap g=o(J), every fatal mixed suffix has H=Ω(J)**, strengthening the previous Ω(J/log J) estimate. More explicitly, neither fatal route is possible when E≤10^(-14) J, and direct fatality alone is impossible when E≤10^(-7) J. These constants are conservative; they are not useful finite-index cutoffs at present. If E>J, the linear budget is already exceeded. These are necessary conditions on *actual fatal suffixes*, not a bound on the actual root trajectory or proof that high-valuation exits occur.

### Proof

Use the exact aggregate envelope (B) below, not the iterated envelope in Agent 7's safety-window theorem. Write M=T+S, H=N+S, v=2k+5, and ell=ceil(log2(16J+32)). The needed external lemma is (V) of [HeightSensitiveSafetyWindow.md](../agent7-746-bitsweep/HeightSensitiveSafetyWindow.md#2-uniform-two-prime-height-sensitive-valuation-lemma):

    v_p(P a^m-Q) ≤ 1000 s (11+ln(J/s))²

for (p,a)=(2,3) or (3,2), ceil(log2(J+2))≤s≤J, 1≤m≤3J, integer coefficients |P|,|Q|≤2^s, and nonzero difference. This lemma includes signed/zero coefficients and multiplicatively dependent rational ratios. It is a paper consequence of Bugeaud–Laurent, not a Lean theorem. We use it only at the final entry.

Suppose first that J>4000 E F², or for the even case suppose J>5,000,000 E F⁴. In either case F≥11 and E<J/100. The initial source band and envelope give

    J/2 ≤ T ≤ M ≤ 2J+1 ≤ 3J,
    J<K≤2J+2≤3J,   K≤k≤K+H≤3J+2,
    0<d<2^(g+3)≤2^E,
    C≤3^S 2^N v≤2^(2H+ell),
    |2^H v-C|≤2^(2H+ell+1)≤2^(2E).

The following coefficient bounds use the full slack in E, including +10. For direct fatality, the exact fatal identity from the previous theorem gives

    d 3^M = D1 2^K-U1,
    0<D1≤2^(H+k+3-K)≤2^(2H+3),
    0<U1=C+2^H(2k+3)≤2^(2H+ell+1).

Both coefficients are ≤2^(2E). Use (V) with p=3, a=2, m=K, s=2E. Its size and exponent hypotheses hold, and the integer difference is strictly positive. We obtain

    J/2≤T≤v3(d 3^M)≤2000 E F²<J/2,

a contradiction. This proves (L1).

For the final adjacent even fatal route, the exact deficit identity gives

    2^(H+w) v = D 2^K + U - d 3^M,
    D=2^(H+k+4-K)-B, U=2^H v-C, w≥2.

The difference U-d 3^M is nonzero since d≥1, M≥J/2, and |U|≤2^(2E)<3^(J/2). Apply (V) with p=2, a=3, m=M and s=2E. Its valuation is at most A=2000 E F²<K. Adding the term D 2^K therefore does not change this valuation, regardless of D's sign. Since v is odd, **H+w≤A**, obtained without assuming any bound on the final same-level run.

The other fatal identity now reads

    d 3^M = D2 2^K-U2,
    0<D2≤2^(H+k+4-K)≤2^(2H+4),
    0<U2=C+2^H(2^w-1)v≤2^(2H+ell+w+1).

Use (V) at p=3, a=2, m=K, s=2E+w. Both coefficients are ≤2^s. We have s≤2E+A<J, s≥ceil(log2(J+2)), and 11+ln(J/s)≤F. The difference is strictly positive, so

    J/2≤T≤v3(d 3^M)
      ≤1000(2E+w)F²
      ≤1000(2E+2000 E F²)F²
      <2,500,000 E F⁴
      <J/2.

This proves (L2). The direct fatal route cannot occur later in a same-level even run because that run strictly increases x away from the unique lower-endpoint fatal coordinate.

### Explicit linear consequence

For r=E/J in (0,1], the function r(11+ln(1/r))^j is strictly increasing for j=2,4, since its derivative is F^(j-1)(F-j)>0. Thus for r≤10^(-14) the right-hand ratio in (L2) is at most 5,000,000·10^(-14)·44^4<1 (using ln 10<2.31). Likewise for r≤10^(-7) the right-hand ratio in (L1) is at most 4000·10^(-7)·28²<1. Hence any fatal route requires E>10^(-14)J. For g=o(J), ell+10=o(J) as well, giving H≥(10^(-14)/2)J for all sufficiently large members of such a family.

The new theorem needs no per-exit depth/valuation bound and no iteration of the p-adic constant. It complements Agent 7's growing safety *window* (which bounds the number of exits unconditionally after a near-maximal exit): an arbitrary number of cheap mixed exits is safe until their aggregate cost becomes linear. The earlier Yu/Matveev theorem below can still be quantitatively sharper when E is polynomially small relative to J. Neither proves that the actual root remains inside a safe budget indefinitely.

## Earlier explicit aggregate fatal budget (Yu and Matveev)

Use the exact #746 literal `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` and coordinates x=2h+5, G(k)=2^(k+3)-2k-3, v(k)=2k+5, Q(k)=2^(k+4)+v(k). An initial odd exit at level J>=2 has P=2^t d, d positive odd, 6*2^J+1<=P<=8*2^J-1. Put g=J-t>=0, T=t+1. Its child has x0=d*3^T at level K with J<K<=J+t+2.

Consider **any finite subsequent chain of successful level exits**, each with m_i>=0 preceding same-level even resets. Put n_i=m_i+1, a_i=0 for an even exit, a_i=t_i+1 for an odd exit, N=sum n_i, S=sum a_i, H=N+S. Let k,x denote the last entry. Set

    E = g+H+ceil(log2(16J+32))+10,
    L = ln(4J+10).

If x is directly fatal or its next level exit is even and fatal (with arbitrary intervening same-level resets), then

    J <= 10^14 E L.                                      (A)

Thus for initial gap g=o(J/log J), every fatal suffix costs H=Omega(J/log J). This bound includes an arbitrary final same-level even run and final even fatal exit **without charging them to H**. If the preceding successful exits all have n_i+a_i<=b, a fatal suffix needs Omega(J/(b log J)) such exits when g=o(J/log J). This is conditional on the cost bound; it is not asserted for the actual root. The explicit constant is intentionally conservative and far too large for present finite cutoffs.

## 1. Exact chain envelope, no step-count restriction

Both genuine level exits obey

    2^(n+a)*y = 3^a [x+(2^n-1)Q(k)],
    1<=n, k<k'<=k+a+1.

This combines the odd and even formulas in HighValuationSafetyWindow.md. Inductively there are nonnegative integers B,C with

    2^H*x = d*3^(T+S)+B*2^K+C,
    K<=k<=K+H,
    C <= 3^S*2^N*v(k).                                  (B)

Initially N=S=B=C=0, k=K. The exact update is

    B' = 3^a [B+(2^n-1)2^H 2^(k+4-K)],
    C' = 3^a [C+(2^n-1)2^H v(k)].

For the bound on C', note 2^H=2^N*2^S<=2^N*3^S. Therefore

    C+(2^n-1)2^H*v(k) <= 3^S*2^(N+n)*v(k),

and v(k)<=v(k'). The level bound follows from n>=1. The key is to fold every accumulated power of three into the *exponent* T+S of one fixed odd coefficient d. The correction bound grows with the aggregate cost rather than the number of exits or an iterated worst-case factor. Lean theorems `small_step`, `extend`, `chain_envelope` establish (B) for the abstract exact exit equations, with no bound on chain length.

## 2. Uniform small-cost assumptions and explicit logarithmic-form estimates

Suppose for contradiction that 10^14 E L<J. Then E<J/100, T>=J/2, J<K<=2J+2, k<=3J+2 and T+S<=2J+1. In particular v(k)<16J+32. The source band after dividing by 2^t gives d<2^(g+3)<=2^E, and d is odd. Put ell=ceil(log2(16J+32)). From (B),

    C <= 2^(N+2S+ell) <= 2^(2H+ell),
    |2^H*v(k)-C| <= 2^(2H+ell+1) <= 2^(2E).

We use the following two explicit consequences of published logarithmic-form bounds. Every logarithm except log2 is natural.

* Yu's two-base rational theorem, p=2 (Lemma 3.1 of Berczes–Hajdu–Luca–Pink, [Results in Mathematics 78 (2023), 116](https://doi.org/10.1007/s00025-023-01871-0)), applied to 3 and d/U with exponents T+S and 1, gives

      v2(d*3^(T+S)-U) < 3*10^12 E L

  for odd nonzero U with |U|<=2^(2E), provided the difference is nonzero. The constant is bounded by 19*35^6*(9/2)*6*(6/5)*2 < 3*10^12, using 20 sqrt(3)<35, ln 2>2/3, ln 3<6/5, ln(2e^5)<6, and height of d/U at most 2E ln 2<2E. The theorem permits rational nonzero bases (including negative ones) and does not require multiplicative independence. If U is even or zero the difference is odd and the same upper bound holds.

* Matveev's rational real product-minus-one theorem (Theorem 3 of [On a variant of Pillai's problem with factorials and S-units](https://doi.org/10.1007/s11139-023-00787-1)) applied to d/D,3,2 with exponents 1,T+S,-K gives, for 0<D<=2^(2E) and nonzero Lambda=(d/D)*3^(T+S)*2^(-K)-1,

      ln|Lambda| > -10^12 E L.

  Indeed 1.4*30^6*3^4.5<1.5*10^11, the respective logarithmic heights can be bounded by 2E,6/5,1, and 1+ln(max(T+S,K))<2L. Unit factors may be omitted; the weaker three-factor numerical constant remains valid.

These estimates are used **only at the final entry**. There is no iteration of their large constants.

## 3. Direct fatality

For a directly fatal entry, x+(2k+3)=2^(k+3). Substitute (B):

    d*3^(T+S) + U1 = D1*2^K,
    U1=C+2^H*(2k+3)>0,
    D1=2^(H+k+3-K)-B>0.

Here U1<=2^(2E), D1<=2^(2H+3)<=2^(2E). Positivity of D1 follows from the exact equality, and Lambda=-U1/(D1*2^K) is nonzero. Hence

    ln|Lambda| <= (2E-K)ln 2 < -J/2,

contradicting Matveev's bound ln|Lambda| > -10^12 E L > -J/100. The generic identity and positivity are kernel-checked in `fatal_identity`.

## 4. Final even fatality with unrestricted final depth

For an adjacent even fatal exit following any same-level even run, the established F2 equation is

    x+(2^w-1)*v(k)=2^(k+4), w>=2,
    Q(k)-x=2^w*v(k).

Multiplying the latter by 2^H and substituting (B) gives

    2^(H+w)*v(k) =
      [2^(H+k+4-K)-B]*2^K + U - d*3^(T+S),
    U=2^H*v(k)-C.

This is `even_fatal_deficit` in the Lean core. Since |U|<=2^(2E) and d*3^(T+S)>=3^(J/2)>2^(2E), their difference is nonzero. By Yu its 2-adic valuation is <3*10^12 E L<K. The other summand is divisible by 2^K, so the valuation of the entire right-hand side equals that of the difference. Since v(k) is odd, this proves

    H+w < 3*10^12 E L.

In particular it bounds w **without including the final run in the hypothesis on H**. Substitution into the first fatal equation now gives

    d*3^(T+S) + U2 = D2*2^K,
    U2=C+2^H*(2^w-1)*v(k)>0,
    D2=2^(H+k+4-K)-B>0.

We have U2<=2^(2E+w), D2<=2^(2H+4)<=2^(2E). Thus the nonzero real form satisfies

    ln|Lambda| <= (2E+w-K)ln 2 < -J/2,

since 2E+w< (2+3*10^12 L)E < J/10. This contradicts the same Matveev lower bound. The contradiction establishes (A) for both fatal shapes. An intermediate same-level reset cannot first hit the lower endpoint G(k) because it strictly increases x.

## 5. Source boundary and next action

The exact arithmetic module imports only Std; the separate original-source wrapper [TernarySuffixSource.lean](TernarySuffixSource.lean) instantiates `Exit` and transports both terminal shapes. Its targeted source/axiom gate succeeded in CI 46330628623. Local check: `lean TernarySuffixBudget.lean` with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a); all five printed exports depend only on propext and Quot.sound. The analytic constants use the cited external theorems; no Lean proof of Yu or Matveev is claimed.

This gives an arbitrary-length aggregate-cost obstruction complementary to the linear **dyadic** budget following an even entry in Agent 7's [OddStreakPrecisionBudget.md](../agent7-746-bitsweep/OddStreakPrecisionBudget.md). The new **ternary** budget begins at any high-valuation odd exit, including secondary resonance, allows all later exit types, and applies even when some later valuations are large. Its main remaining obstacle is an actual-root upper bound on the cost between high-valuation events (or another global mechanism). No new 50,000 cutoff, root verdict, or Canonical37 decrement follows.
