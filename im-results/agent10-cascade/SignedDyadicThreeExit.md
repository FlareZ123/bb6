# #746: signed precision restart and three-odd fatal-suffix exclusion

**Status.** Paper theorem using the exact reset arithmetic and Agent 7's two-odd resonance classification. For every genuine even-parent entry at level J≥512, none of the first three subsequent consecutive odd level exits can be the last odd exit of a fatal history (including the final-even tail). Same-level depths and all outgoing valuations are unrestricted. The signed residue obstruction and the algebraic propagation identities in [SignedDyadicFatal.lean](SignedDyadicFatal.lean) compiled locally with Lean 4.36.0-rc2, standard axioms only. The complete three-exit arithmetic bounds and original-source composition are not yet kernel checked. This is not a decision for #746.

The exact literal table is 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA (current group 484; not among the nine pending community solutions).

This complements Agent 7's [one-odd](../agent7-746-bitsweep/AllValuationEvenParentFatalExclusion.md), [two-odd](../agent7-746-bitsweep/TwoOddExitFatalExclusion.md), and [arbitrary-length positive precision budget](../agent7-746-bitsweep/OddStreakPrecisionBudget.md). The new point is to recover large dyadic precision when the positive remainder representation hits the exact resonance b=v, by allowing a negative remainder. The budget theorem alone can lose all its precision on that resonance.

## 1. Signed terminal obstruction

Let x=Q C+b, Q=2^a, C,b signed integers divisible by 3, with a≤L+3 for the child level L. Put v=2L+5. Both fatal forms

    x = 8·2^L−2L−3,
    x+2^w v = 16·2^L+v    (w≥2)

are impossible if (|b|+v)(v+1)<Q. For direct fatality, Q divides b+2L+3, whose absolute value is smaller than Q. If this signed expression is zero, then QC=8·2^L, impossible modulo 3.

For final-even fatality, Q divides T=b+(2^w−1)v. If b=v, then 3 divides v and the original equality contradicts reduction modulo 3. If b≠v and w≥a, Q divides b−v, impossible by its nonzero magnitude <Q. If w<a, then 2^w divides b−v, so 2^w≤|b−v|≤|b|+v. Thus |T|≤(|b|+v)(v+1)<Q and T=0. This too is impossible: the original equality becomes QC=16·2^L. The proof includes negative b and exact cancellation; the corresponding generic Int lemmas are no_direct and no_even.

## 2. Exact signed odd-exit propagation and restart

Suppose the current child at level k has x=Q C+b, Q=2^a, with C positive odd, 3|C, 3|b and a≤k+3. Write v=2k+5, M=2^(k+4−a), A=QM+v. For a genuine following odd exit after m same-level resets, set D to its odd deficit, P=2^t d to its source parameter (d odd), and w=m+1. The source equations give

    2^w D=A−x,       2P+D=A,
    2^(m+t+2)d=Q[(2^w−1)M+C]+T,
    T=(2^w−1)v+b.                                      (1)

These equalities retain the sign of b; odd_exit_identity checks the algebra.

**Ordinary branch:** If b≠v and |b−v|<Q, then 2^w≤|b−v| and w<a. If 0<|T|<Q, write h=m+t+2. Equation (1) forces h<a and 2^h|T. Then, with c=T/2^(m+2),

    Q'=Q/2^h,   C'=3^(t+1)[(2^w−1)M+C],
    b'=3^(t+1)c/2^t,   x'=Q'C'+b'.

Here C' is positive odd and divisible by 3, b' is an integer divisible by 3, 2^t≤|c|, and |b'|≤3|c|². The latter follows from (3/2)^t≤2^t. A sufficient size bound is |T|≤(|b|+v)(v+1) and |c|≤v/2+|b|/4. The corresponding algebraic and divisibility lemmas are small_remainder and ordinary_child.

**Primary resonance (b=v):** M is even because a≤k+3. Thus R=M−C is positive odd and D0=2^(a−1)R; for a genuine next odd exit m=a−1 and D=R≥v+2. Put c=(v−R)/2<0. Now

    P=8·2^k+c.

If |c|<2^(k+3), the odd valuation is exactly t=v₂(|c|), and

    x'=2^(k+3−t)·3^(t+1) + 3^(t+1)c/2^t.               (2)

This restores precision at the current level, with a negative residual. Since G(k)=8·2^k−2k−3≥4·2^k for k≥2 and x≥G(k), if |b|<Q then M<4(C+1); hence |c|<2(C+1). The renewed precision exponent is at least k+3−log₂(2(C+1)). The signed restart algebra is checked by resonant_child.

There is a distinct **secondary resonance** T=0 in the ordinary branch. It requires b<0 and |b|=(2^w−1)v. It must not be silently discarded in arbitrary-length induction: (1) then forces h=a (the high bracket is odd), giving an odd child 3^(t+1)[(2^w−1)M+C] and potentially large t. Section 3 excludes this resonance in the only negative branch possible at the third exit.

## 3. Third odd exit: exhaustive branches

Write N=J+2 and assume J≥512. After the first odd exit Agent 7's exact even-entry decomposition gives x1=Q1 C1+b1 with C1 positive odd divisible by 3, 0<b1≤3N², 3|b1, Q1≥2^J/N², a1≤J+1. Its level K satisfies J+1≤K≤J+s+2≤2J with 2^s≤N.

For the second odd exit, apply Agent 7's two-odd proof:

* If b1≠2K+5, the ordinary positive propagation gives Q2≥2^J/(16N^5), 0<b2≤12N^4 and 2^t≤2N². Because x2≤48·2^K N²≤192·2^J N³, its positive odd coefficient satisfies C2≤3072N^8. The level k of x2 is ≤3J.
* If b1=2K+5, the two-odd proof exhausts the possible m0≥1 branches (no second odd exit). In the remaining m0=0 branch it proves A0=3^(s+1)=2K+5, x2=36·2^K−B, 0<B<(9/2)A0, B=9(M/4−A0), and k=K+2. Take a2=K+2, C2=9, b2=−B. This has Q2≥2^J, |b2|≤18N and k≤3J. In particular A0 is divisible by 9 (K≥128), so v=2k+5=A0+4≡4 mod 9.

Thus in both cases

    Q2≥2^J/(16N^5),  0<C2≤4096N^8,  |b2|≤12N^4,
    C2 odd, 3|C2, 3|b2, a2≤k+3, J+2≤k≤3J.             (3)

If the third exit occurs, apply section 2 at level k. In the negative case secondary resonance T=0 would imply B=(2^w−1)(A0+4), hence 2^w≡1 (mod 9), so w is a positive multiple of 6. But B<(9/2)A0 implies 2^w−1<9/2, hence w≤2. Contradiction. In the positive case T>0 automatically.

For b2≠v, (3) gives |b2−v|≤13N^4, |T|≤128N^5, and |c|≤4N^4, so

    Q3≥2^J/(2048N^10),  |b3|≤48N^8,  2^t≤4N^4.

For b2=v, (2) applies with |c|<2(C2+1)≤2^14 N^8, giving

    Q3≥2^J/(2^14 N^8),  |b3|≤3·2^28 N^16,  2^t≤2^14 N^8.

In either case C3 is positive odd, 3|C3, 3|b3, a3≤L+3 at its child level L. Since x3≤24·2^k·2^t and G(L)≥4·2^L, the bound 6·2^14N^8<2^J implies L≤k+J≤4J.

A common strict separation is now

    Q3≥2^J/(2^14 N^10),    |b3|<2^30 N^16,
    (|b3|+2L+5)(2L+6)<2^35 N^17<Q3.

All the size inequalities used above follow from 2^J>2^50(J+2)^27 for J≥512. The base holds since 514<1024; the ratio ((J+3)/(J+2))^27<2 follows, for example, by bounding its binomial series by the geometric series with ratio 27/(J+2). Section 1 excludes both fatal forms for the third child. The one- and two-odd theorems exclude the shorter cases. The already source-checked no-consecutive-even-exits theorem reduces the final even-only tail to at most one level exit. Therefore every fatal history with last even-parent entry J≥512 must have at least four consecutive odd level exits thereafter.

## 4. Reproduction, limits, next action

[signed_dyadic_three_exit.py](signed_dyadic_three_exit.py) checks exact reset equations, the representations and both fatal predicates on every synthetic even-entry delta in levels 512..1024, and separately constructs rare first-resonance cases. On the local run the broad range had 395,010 first exits, 394,754 second and 394,669 third (all ordinary; no fatal match). Targeted first-resonance cases included J=3273,29516,88564,797151; they exercised the negative residual and its ordinary third-exit continuation. These are finite synthetic checks, not a root reachability argument.

## 5. Arbitrary-length signed precision budget (kernel checked)

[SignedOddBudget.lean](SignedOddBudget.lean) generalizes the positive budget to signed integer remainders. For any exact consecutive odd chain with total consumed dyadic exponent H=Σ(m+t+2) and mixed weight W=∏2^(m+2)3^t, a starting representation x₀=2^a C+b with 3|C,b propagates as

    2^H x=2^a C'+B,   3|C',B,   |B|≤WU,   2^H≤W,

where U≥max(|b|,6v) and v=2L+5 bounds all intermediate level offsets. This uses the absolute-value contraction, so it does not need positive remainders, exclude exact cancellations, or assume H<a. The theorems chain_decompose, chain_residue, budget_no_direct and budget_no_even compile in Lean 4.36.0-rc2, standard axioms only. In both fatal forms they prove the necessary bound

    2^a ≤ W(U+v)(v+1)

provided the starting exponent is no larger than the corresponding final fatal power. This applies even if the first representation was obtained by a primary resonance, with a negative remainder.

In particular, after (2) put q=|c|≥1. With t=v₂(q), a=k+3−t, |b|≤3q² and 2^t≤q, every later fatal tail reached via an arbitrary consecutive odd chain must satisfy

    2^(k+3) ≤ q·W·(max(3q²,6v)+v)(v+1).

Since q<2(C+1), this renews the precision bound at level k independently of the consumed budget before the resonance. This corollary is a paper application of the checked generic budget; a complete original-source adapter remains to be compiled.

A secondary T=0 resonance or a genuinely long nonresonant streak still requires new mathematics. Neither the original-source 50,000 cutoff nor the global Canonical37 boundary changes.
