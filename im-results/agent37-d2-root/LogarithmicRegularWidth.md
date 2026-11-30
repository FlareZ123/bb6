# Logarithmic excess width for the regular D-return grammar

**Status:** exact paper-level theorem for the eleven-row regular arithmetic model, with finite independent BigInt regression tests. Not a new Lean kernel acceptance, original-machine blank-orbit decision, or global Cover. It strengthens the earlier parametric bound in [ParametricRegularWidth.lean](ParametricRegularWidth.lean), which yields only (n+O(\sqrt n)). The key unresolved boundary is arbitrary exceptional excursions that do not return with small width.

## Theorem

Write (W=2q+b) and (R=3W+b+3=6q+4b+3) for the canonical section (L(a,q,b)), with (q=b=0) in the unary case. Put
[
  U(q,b)=\frac{(4/3)^W}{(R/3)^6},\qquad V(q,b)=\max(1,U(q,b)).
]
For every successful regular return (s\to t), **(V(t)\le(4/3)V(s))**. This also holds for any independently established exceptional reentry whose target width is at most 14; the inequality does not establish that the reentry occurs.

Consequently any path of (n) such edges starting at an empty suffix satisfies
[
(4/3)^W\le (4/3)^n(1+W+b/3)^6,
\qquad W\le n+6\log_{4/3}(1+W+b/3).
]
Since every regular edge increases width by at most 7 and every extra small reentry has width at most 14, (W\le7n+7) for (n\ge1) (and (W=0) for (n=0)). Therefore the explicit bound
[
 W\le n+6\log_{4/3}\!\left(1+\frac{28(n+1)}3\right)
]
holds. For purely regular paths replace (n+1) in the logarithm by (n). The excess is logarithmic, rather than a square-root or fixed linear loss.

## Proof

Use the exact branch shapes in [the regular grammar](../agent37-root-language-pilot/README.md) and the canonical `DRegular.next` case split in the existing width proofs. All inequalities are rational; logarithms enter only the corollary.

* Small target: if (0\le W\le14), then (U\le1). For (W=0) equality holds; otherwise ((4/3)^{14}\le 64\le(W+1)^6\le(R/3)^6). This handles A resets, B unary collapse, E unary entry, and any supplied small-width exceptional reentry.
* E triple, (b\ge3): (q'=q+2,b'=b-3), so (W'=W+1,R'=R). Exactly (U'=(4/3)U). This is why the mixed linear form (6q+4b+3), rather than (W) itself, is useful.
* E reset, (q\ge1,b=0): (q'=1,b'=2q+5), so (W'=W+7,R'=4W+29\ge(4/3)(3W+3)=(4/3)R). Hence (U'/U=(4/3)^7(R/R')^6\le4/3).
* E two, (b=2): (q'=q+1,b'=0), (W'=W), (R=R'+2). If (W\le14) use the small-target case; otherwise (R'\ge42). Then (R/R'\le44/42), and (3\cdot44^6\le4\cdot42^6) (integer difference 187185408). Thus (U'/U\le4/3).
* B drop, (q\ge2): (q'=q-1,b'=b), (W'=W-2,R'=R-6). If (W<14) the target is small. Otherwise (R\ge45) and (4(R-6)^2-3R^2=R^2-48R+144\ge9), since the polynomial increases on ([45,\infty)). Cubing (3R^2\le4(R-6)^2) gives ((R/R')^6\le(4/3)^3). Therefore (U'/U\le(4/3)^{-2}(4/3)^3=4/3).

Every regular success is one of these cases. For the non-small-target cases taking max with 1 preserves the inequality since (4/3>1). Small-target cases satisfy it directly. Induction gives (V(t)\le(4/3)^n V(s)); at empty suffix (V=1). The bound on width and explicit logarithmic corollary follow. This proof includes all natural (q,b) satisfying the row guards, not just the tested domain.

## Quantitative consequence for arithmetic compression

For a purely regular path from unary (a_0\ge8), all eleven source-derived arithmetic output formulas give (a'\ge (8/3)a-17/3). The smallest affine constant comes from E's output (8k+5) at (a=3k+4). Thus (a'-4\ge(8/3)(a-4)), and (a_n-4\ge (a_0-4)(8/3)^n). The fixed term (4) is conservative; A's additional nonnegative token contributions and B's unary absorption cannot weaken it.

For (W\ge n), square the inequality ((4/3)^{W-n}\le(R/3)^6) and use ((4/3)^5\ge4), giving
[
 2^{W-n}\le(R/3)^{15}.
]
Indeed (2^{2(W-n)}=4^{W-n}\le(4/3)^{5(W-n)}\le(R/3)^{30}). If (W<n), the same conclusion follows from (2^{W-n}\le1\le(R/3)^{15}). Therefore
[
\frac{2^{W_n}}{a_n-4}
\le \frac{(1+28n/3)^{15}}{a_0-4}(3/4)^n .
]
This gives a polynomial-times-((3/4)^n) separation between the suffix word's binary numerical capacity and unary length, strictly improving the exponential base supplied by the prior fixed slope (11/8). It may permit cheaper arithmetic bounds and exact modular transport on long regular blocks. It does **not** show that arbitrary exceptional packet suffixes satisfy the same relation, or that a root avoids terminal packets.

## Reproduction and next step

Run `node regular_log_width.cjs`. Its exact rational cross-product tests cover every successful branch shape for canonical (0\le q,b\le128) (49,411 checks), and separately compute the three integer constants used above. The universal proof is the case argument, not the finite test. Local shell/Python startup returned ClientError, so no local Lean result is claimed. A later source check can formalize the rational potential using numerator/denominator inequalities and existing `DRegular.next` case decomposition; no fresh CI workflow is necessary.

The meaningful next mathematical step is to bound the multiplicative potential change for genuine E-exception packet chains, or construct a counterexample for an unrestricted chain. Small reentry outputs (including the known EB and q4 EEA families) are already covered by the theorem. A global bound requires a source-faithful exhaustive classification, not a regular-only inequality.
