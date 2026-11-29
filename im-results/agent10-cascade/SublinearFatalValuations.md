# Sublinear valuations throughout every fixed last-odd suffix

**Status:** new non-effective paper theorem using the Schmidt–Schlickewei p-adic Subspace Theorem. It is an all-index necessary condition on every prepared fatal trajectory of #746, not an original-machine Lean proof, not a numerical cutoff, and not a blank-root decision.

**Result.** Fix an integer r>=1 and a real eta>0. There exists a level threshold L0(r,eta) such that, in any fatal trajectory ending at level L>=L0 which has at least r odd level exits, each of the last r odd exits has source level k and parameter valuation t satisfying

```
t < eta*k.
```

The last odd child may be directly fatal or followed by any number of same-level even resets and the final adjacent even level exit. In particular, no last odd exit with t>=eta*k is possible for sufficiently large k, for *any* eta>0. More generally an odd exit of any fixed positive fractional valuation cannot be followed by fatality within any fixed number of further odd level exits (provided the intervening level exits are odd).

This strengthens the near-maximal fixed-gap results [NearMaxDirectFatal.md](NearMaxDirectFatal.md) and [NearMaxEvenFatal.md](NearMaxEvenFatal.md) in asymptotic scope, but is non-effective and does not replace their explicit thresholds.

## 1. Sparse dyadic sum lemma

Let m be fixed. Consider any sequence indexed by increasing positive integers n, of nonzero integers

```
Z_n = sum_{i=1}^m a_{i,n}*2^(b_{i,n}),
```

where each b_{i,n} is a nonnegative integer O(n) and the integer coefficients satisfy log(max(2,|a_{i,n}|))=o(n), uniformly in i. Then

```
v3(Z_n)=o(n).                                  (S)
```

No distinct-exponent condition, nondegeneracy of subsums, fixed coefficient restriction, or bounded number of prime factors of the coefficients is required. In particular arbitrarily close exponents and exact cancellations of proper subsums are permitted.

**Proof by induction on m.** For m=1, v3(Z)=v3(a)<=log_3|a|=o(n). For m>1, assume to the contrary that v3(Z_n)>=c*n on an infinite subsequence for some c>0. Discard zero terms (pass to a subsequence with a constant nonzero support). If fewer than m terms remain use induction.

Set X_{i,n}=a_{i,n}*2^(b_{i,n}), all nonzero. Use S={infinity,2,3} in the rational p-adic Subspace Theorem. At infinity and at 2 take the coordinate forms X_i. At 3 take the m independent forms sum_i X_i, X_2,...,X_m. Normalize |p|_p=1/p. Their product satisfies

```
prod_{v in S} prod_i |L_{v,i}(X_n)|_v
 = (prod_i |a_{i,n}| * |a_{i,n}|_2) *
   |Z_n|_3 * prod_{i>=2}|X_{i,n}|_3
 <= exp(o(n))*3^(-c*n).
```

All vectors are integer and their multiplicative projective height is at most max_i |X_{i,n}|=exp(O(n)). For a sufficiently small fixed delta>0 the product is <H(X_n)^(-delta) eventually. The p-adic Subspace Theorem places these vectors in a finite union of proper rational linear subspaces; hence a fixed nonzero integer relation sum_i c_i X_{i,n}=0 holds on an infinite subsequence. (Equivalently use the unnormalized integer-vector formulation with max coordinate norm. Both give this conclusion.) For a statement and reference to the general theorem see [Schmidt–Schlickewei Subspace Theorem, §3 of *Towards a Schinzel–Wójcik theorem for number fields*](https://doi.org/10.1007/s40879-025-00819-8), and Bombieri–Gubler, *Heights in Diophantine Geometry*, Ch. 7.

Choose j with c_j!=0. Eliminate its term:

```
c_j*Z_n = sum_{i!=j}(c_j-c_i)*a_{i,n}*2^(b_{i,n}).
```

This is nonzero, has at most m-1 terms, and its integer coefficients still have logarithmic size o(n), since the c_i are fixed. Induction gives v3(c_j*Z_n)=o(n), contrary to v3(Z_n)>=c*n. This handles all degenerate subspaces without needing to classify them. QED.

**Uniform interpretation.** Whenever the term count is fixed, the dyadic exponents are O(n), and a uniform subexponential coefficient envelope is specified, the maximum possible normalized valuation tends to zero. Otherwise choosing one counterexample for each of an unbounded sequence of n would contradict (S). The theorem does not yield an explicit threshold.

## 2. Last odd exit

Use the established cascade coordinate x=2h+5 and level condition G(k)<=x<G(k+1), G(k)=2^(k+3)-2k-3. At odd source level k, write t=v2(P), P=2^t*d, d odd, and output x'=3^(t+1)*d. The new level k' satisfies k<k'<=k+t+2, and t<=k by the parameter band 6*2^k+1<=P<=8*2^k-1.

The final odd child of level L must satisfy one of the fatal conditions (see the existing source-connected no-two-consecutive-even-level-exits theorem):

```
F1: x=2^(L+3)-(2L+3),
F2: x=2^(L+4)-2^w*(2L+5)+(2L+5), w>=2.
```

In F2, w<L+4 for L>=2 by the child band. Each expression is a sparse dyadic sum with at most 3 terms, polynomial coefficients in L, and exponents O(L). Apply (S) with n=L. Thus v3(x)=o(L). Since t+1<=v3(x), the final odd valuation is o(L). From L<=k+t+2 it follows that k=L-o(L), so t=o(k). This conclusion is uniform over the allowed w and all source parameters.

For direct fatality one can alternatively obtain an effective O(log^2 L) bound by Yu's p-adic logarithmic-form bound on 2^(L+3)/(2L+3)-1, since 3 divides x only when 3 does not divide 2L+3. The Subspace Theorem gives the same asymptotic conclusion simultaneously for F1 and F2.

## 3. Induction backwards through an arbitrary fixed number of odd exits

Write x_i for the odd child coordinates, so x_i is the level entry before the next odd exit, with level k_i. Let w_i=m_i+1, where m_i is the number of intervening same-level even resets at level k_i, and t_i the next odd parameter valuation. Exact reset arithmetic yields

```
2^(w_i+t_i+1)*x_{i+1}
 = 3^(t_i+1) * [x_i+(2^w_i-1)*(2^(k_i+4)+2k_i+5)].   (R)
```

All levels up to the final child are <=L. Also w_i<=L+5: the exact deficit relation
2^w_i D_i=2^(k_i+4)+2k_i+5-x_i, with D_i positive, bounds w_i by the logarithm of the positive right side. These bounds do not assume small even depth or small t_i.

Start with x_final at level L. We prove backwards, for each fixed distance j, that:
- the valuation of the odd exit producing x_{final-j} is o(L);
- k_{final-j}=L-o(L);
- there is a nonnegative s=o(L) for which 3^s*x_{final-j} is a sum of at most 3+4j dyadic monomials with integer coefficients of logarithmic size o(L) and exponents O_j(L).

The base is Section 2, with s=0. Suppose the representation holds for x_{i+1}. By (S), v3(3^s*x_{i+1})=o(L). Hence the valuation t_i of the odd exit producing x_{i+1} is o(L), since t_i+1<=v3(x_{i+1}). Rearrange (R):

```
3^(s+t_i+1)*x_i =
  2^(w_i+t_i+1)*(3^s*x_{i+1})
 -3^(s+t_i+1)*(2^w_i-1)*(2^(k_i+4)+2k_i+5).
```

The first term merely shifts all existing dyadic exponents by O(L); the second expands into exactly four dyadic monomials whose coefficients have logarithmic size o(L), because s+t_i+1=o(L) and k_i<=L. The new sum is nonzero because x_i>0. Thus the representation propagates with s'=s+t_i+1=o(L). Apply (S) again to bound the valuation of the exit that produced x_i by o(L). Also k_{i+1}<=k_i+t_i+2 and k_{i+1}=L-o(L) imply k_i=L-o(L). This completes the fixed-distance induction.

Taking j up to r-1 establishes the result. If an earlier even level exit lies between these odd exits, the displayed recurrence must be expanded to include it; the stated theorem assumes the last r odd exits are consecutive as level exits. Equivalently, the theorem applies to the final consecutive odd streak and its possible last adjacent even fatality. We do not claim the same result across arbitrary earlier intervening even level exits here.

## 4. Interpretation

The obstruction is considerably stronger than t<=k-13 or a lower bound of order k/log k on k-t: for every fixed eta>0 the entire last-odd range t>=eta*k is absent eventually. It extends to each fixed-depth odd inverse cone, not merely the final edge. The proof accommodates arbitrarily deep same-level even rays, exact resonance, and unbounded valuations elsewhere in the orbit.

This is useful in asymptotic analysis of possible inverse-cone branch jumps, but **does not exclude fatal trajectories with small valuations or an increasing number of odd exits**. The genuine root is observed to have modest valuations, so no root exclusion or new finite index bound follows directly. No effective value of L0 is asserted. The original source-certified 50,000 bound and global residual count are unchanged.
