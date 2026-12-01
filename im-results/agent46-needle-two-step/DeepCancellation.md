# Unbounded-depth exact large cancellations in Space Needle terminal ancestry

Agent46, 2026-12-01. Paper-level theorem, exact modular witnesses; no blank-orbit decision. Extends [ForcedCancellation.md](ForcedCancellation.md).

## 1. Fixed-history exact cancellation classifier

Let a fixed inverse word j_1,...,j_s consist of positive denominator indices. Initialize L_0=1,d_0=0,S_0=0 and put

    L_i=L_(i-1)(2^j_i+3),
    C_i=d_(i-1)+L_(i-1)(5-2j_i),
    d_i=2^j_i C_i,
    S_i=S_(i-1)+j_i.

Write L,d,S for the final coefficients and B=d+5L. Starting at terminal T=2^(N-1), the candidate node after this history is (2^(N+S)+d)/(2L). Each prior quotient is (2^(N+S_(i-1))+C_i)/L_i. The accepted source-affine inverse theorem gives exactly these expressions; a legal quotient must be odd and >=3.

An exact large cancellation at the next index m>=4 forces k=(N+S)/m positive even and

    m=(3^k+B)/(2L),     N=km-S.

Put X=2^m, Y=-3, and G_k(X,Y)=(X^k-Y^k)/(X-Y), understood as the polynomial sum. For these parameters the next numerator is 2^(km)-3^k=(2^m+3)G_k. Full denominator divisibility is therefore exactly L | G_k. This suffices for **all prior integrality tests**: if L_i divides F_i=2^(N+S_i)+d_i, then F_i=2^j_i(F_(i-1)+L_(i-1)(5-2j_i)) and L_i is odd, so L_i divides the prior-edge numerator and L_(i-1) divides F_(i-1). The induction begins because L|G_k implies L|2^(km)-3^k, and -3^k=C=d+L(5-2m). The numerators before multiplication by 2^j_i are odd for N>=2; hence their integral quotients are odd. Positivity is an additional exact test. For a fixed history all prior quotient inequalities hold for sufficiently large N. The final quotient is >=3 when 2^m-3>=3L, since G_k>=G_2=2^m-3 for even k>=2 and X>3.

Thus there is a constructive finite modular decision for the existence of arbitrarily large exact cancellations extending any **fixed** history. Let t be a common multiple of the multiplicative orders of 2 and -3 modulo L (use t=1 for L=1). The residue of 3^k modulo M=2Lt determines integrality of m and m modulo t. The matrix U=[[2^m,1],[0,-3]] has U^t upper triangular unipotent modulo L, so U^(Lt)=I modulo L. Its upper-right entry in U^k is G_k. Consequently the modular part of the full test depends only on k mod Lt and 3^k mod M, together with parity. Factor M=3^a M_0 with gcd(M_0,3)=1. Above k>=a this state is periodic with period P=lcm(2,Lt,ord_M0(3)); before a the finite prefix is checked separately. For any surviving periodic class, m and N grow exponentially with k, eventually satisfying m>=4, N>=2 and all quotient inequalities. Also m>=4k+2 eventually, so it lies **outside** the existing conservative ordinary cutoff with H=2k because |C|=3^k<2^(2k). Conversely an empty periodic roster excludes arbitrarily large cancellations for this fixed history. A finite preperiod or small initial representatives still require their own positivity tests. This is not a bound on the number of histories.

## 2. Unbounded depth theorem: repeated index-one histories

**Theorem.** For every positive integer s, there exist arbitrarily large exact cancellations immediately after s consecutive reverse indices equal to 1 from some terminal power of two if and only if s=3 mod4. More strongly for the other s there is no such cancellation at any m>=4. For every s=3 mod4 the construction has an infinite progression of even k, and produces legal inverse histories of length s+1, with the final m outside the ordinary range for all sufficiently large k.

**Proof.** The s-fold affine history has

    L=5^s, d=2*5^s-2^(s+1), B=7*5^s-2^(s+1), S=s.

This follows by induction from d_i=2(d_(i-1)+3L_(i-1)). Exact cancellation forces

    3^k=5^s(2m-7)+2^(s+1),   N=km-s,   k>0 even.

In particular 3^k=2^(s+1) mod5^s. Modulo 5 this requires s odd. For s=1 the equation gives k=2 mod4 and m=(3^k+31)/10=0 mod4 (3^k=9 mod40). The prior integrality condition is N=1 mod4, inconsistent with N+1=km.

For odd s>=3, reduction modulo 8 gives 3^k=1, 5^s=5, 2^(s+1)=0, so m=2 mod4. Therefore 2^m+3=2 mod5, coprime to L. The full final divisibility now reduces to 2^(km)=3^k mod5^s, equivalently

    km=s+1 mod t, where t=4*5^(s-1).

Indeed 2 generates the units mod5^s. The same holds for 3: both 2 and 3 have order 4 mod5, and v5(2^4-1)=v5(3^4-1)=1. Elementary binomial lifting gives order 4*5^(s-1) at level s, hence both generate the full unit group. For clarity, if x=1+5^a u with a>=1 and 5 not dividing u, then the binomial expansion gives v5(x^5-1)=a+1; if 5 does not divide h, it gives v5(x^h-1)=a. Iterating yields v5(x^h-1)=a+v5(h). This also proves the valuation identity used below. Since k even and m=2 mod4, km=0 mod4. Necessarily s=3 mod4.

Conversely fix s=3 mod4. Choose a positive k_0 solving 3^k_0=2^(s+1) mod5^s. Such a k_0 exists uniquely mod t, and is 0 mod4. Since both generators have order t, gcd(k_0,t)=gcd(s+1,t). For h>=0 put k=k_0+th and

    m(h)=(3^k+7*5^s-2^(s+1))/(2*5^s).

This is always integral; it has m(h)=2 mod4. Let Q=5^(s-1). For h>h', the difference is

    2*5^s (m(h)-m(h')) = 3^(k_0+t h') (3^(t(h-h'))-1).

Because v5(3^t-1)=s, binomial lifting gives v5(m(h)-m(h'))=v5(h-h'). Thus h -> m(h) mod Q is a bijection on 0,...,Q-1. The congruence k_0 m=s+1 mod Q has a solution because gcd(k_0,Q)=gcd(s+1,Q). Choose its preimage h_0. For every h=h_0+Qz with z>=0, k stays fixed mod t and m(h) stays fixed mod Q; also km=0=s+1 mod4. CRT gives km=s+1 mod t.

Therefore 5^s divides 2^(km)-3^k. Also D_m divides it by geometric factorization. The factors 5^s and D_m are coprime, so full divisibility holds. Section 1 gives every prefix quotient integral and odd. For sufficiently large z all quotient inequalities hold, N=km-s>=2, m>=4k+2. The exact source parent equivalence then realizes the entire inverse word from terminal 2^(N-1). The final m grows without bound with z. QED.

The valuation-zero history has an especially transparent form: b_s=1+2^s(T-1)/5^s. Its prior integrality condition is T=1 mod5^s, or N=1 mod t. This agrees with km=s+1 mod t above.

## 3. Explicit independently reproducible families

The following fixed histories have a positive even k_0 and a period P such that every k=k_0+Pz (z>=0) supplies an actual large-cancellation extension, already positive and outside the ordinary range at z=0. The coefficient m is the exact integer (3^k+B)/(2L); N=km-S.

| History | L | d | S | k_0 | P | m mod t |
|---|---:|---:|---:|---:|---:|---:|
| 6,1 | 335 | -494 | 7 | 390 | 44220 | 17 (t=132) |
| 1,1,1 | 125 | 234 | 3 | 1172 | 12500 | 82 (t=100) |
| 3,2,5 | 2695 | -11936 | 10 | 60 | 1131900 | 66 (t=420) |

For the relatively compact third example, m=7864778900782226997086166 and N=471886734046933619825169950. The other examples are preserved as exact decimal integers in the JSON file. For each witness the script verifies period, affine-prefix divisibility, full geometric quotient residue, positivity bounds and m>=4k+2. These inequalities persist for larger k: m increases exponentially, and for even increments its increase already exceeds 8 at each starting witness. It also constructs repeated-index-one progressions at s=3,7,...,31 using digit lifting, without materializing the huge m or terminal counter. The repeated-family theorem itself is a paper proof for **every** s=3 mod4, not an extrapolation from these examples.

Run `node deep-cancellation.js`; compare deep-cancellation.json. The script checks exact arithmetic; local Lean tool execution was unavailable. The original source inverse arithmetic equivalence is already accepted, but this new proof has not itself been kernel-compiled.

## Consequence for research

The large-exception branch of the exact affine terminal inverse solver cannot simply be dropped at some fixed depth or after a long run of ordinary index-one inverses. There exist legal terminal ancestries with arbitrarily long such prefixes followed by arbitrarily large m. This does **not** show that any of these histories connect to the actual blank root 3. It isolates the remaining requirement: an authentic-root invariant, not a uniform prohibition of large exceptions over all terminal powers. The ordinary candidate search and all-time blank reachability remain open.

## Kernel verification update (2026-12-01)

[DeepCancellationArithmetic.lean](DeepCancellationArithmetic.lean) checks the necessary repeated-index-one classification for all s, the exact progression k=1172+2500z at s=3, and a genuine four-edge chain using the full quotient, oddness, positivity, and an unbounded last index m>=z. Successful targeted Lean 4.36.0-rc2 run [46638861574](https://github.com/FlareZ123/bb6/actions/runs/46638861574) at cce1b1c5573e6b378ec404b8c5af875a39b8f604. The general sufficiency theorem for all s=3 mod4 remains paper-level. The new original-source bridge DeepCancellationSource.lean is pending separate CI.
