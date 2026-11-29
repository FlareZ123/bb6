# Parametric branch-29 signed-block closure: 30/31 root residues

**Status:** exact symbolic computation with a reproducible checker; Node CI run 46274670449 passed all 30-family, 183-Safe-family, and zero-open-leaf assertions. Not yet a Lean-kernel theorem and not yet a complete BB(6) proof.

## Result

The source-rooted branch-29 analysis in **Branch29Roster31.lean** leaves 31 possible residues
\(k\bmod 2048\). The signed-block experiment can be strengthened from a finite scan of
numerical feeder parameters to a finite *parametric* tree for 30 of those 31 residue
classes.

For every listed residue \(r\ne2047\), the checker closes the entire affine family
\[
  k=r+2048j,\qquad j\in\mathbb N,
\]
not merely a bounded range of \(j\). It recursively partitions \(j\) into congruence classes
only when the exact modular guards require it, then applies the affine F/EF/SF transitions.
Every terminal family is Bad; no open family remains.

The only residue not closed by this finite parametric construction is \(r=2047\), where
\(k+1=2048(j+1)\) has unbounded 2-adic valuation as \(j\) varies. This is now the single
exceptional cylinder to prioritize.

## Exact feeder-to-block coordinates

Write \(c=3k+4\) and \(t=k+1\). The raw signed feeder starts at
\[
  a_0=29-32c,\qquad b_0=55-64c.
\]
Its first F edge is forced because \(b_0\equiv3\pmod4\). The endpoint is
\[
  a_1=(a_0-3)/2=13-16c=-48t-3,
  \qquad
  b_1=b_0+a_0=84-96c=-288t-12.
\]
Set \(u=48t\), \(D=96t+18\). Then exactly
\[
  a_1=-u-3,\qquad b_1=6-4u-D.
\]
Thus the checker evaluates its Bad predicate on the actual raw signed coordinates at the
forced-F endpoint, not on a proxy state.

On the residue family \(k=r+2048j\), the block start is
\[
  u_0=294912j+144(r+1),\qquad
  D_0=589824j+288(r+1)+18.
\]

The transitions are the exact compressed raw inverse rules:
- \(F:(u,D)\mapsto(u/2,D+3u+3)\), when \(u\) is even;
- \(EF:(u,D)\mapsto(u+(D+8)/8,D/4+4)\), when \(u\) is odd and \(D\equiv0\pmod8\) (raw E followed by forced F);
- \(SF:(u,D)\mapsto(u+(D+20)/8,D/4-1)\), when \(u\) is even and \(D\equiv4\pmod8\) (raw S followed by forced F).

The Bad-leaf predicate is the existing signed modular obstruction: set
\(a=-u-3\), \(b=6-4u-D\), then test failure of Allowed(a,b), the positive-even/eight
condition, the \(7/7\pmod8\) condition, the \(1/5\pmod{16},6\pmod8\) condition, and the
\(5/1\pmod{32,16}\) condition. These are the same signed Bad clauses used by the existing
source-lift development.

## Parametric splitting rule

For an affine family
\[
  (u,D)=(A n+B,C n+E),
\]
split \(n\) modulo
\[
 P=\operatorname{lcm}\left(
      \frac{32}{\gcd(A,32)},
      \frac{16}{\gcd(C,16)}
    \right).
\]
On each refined family, \(u\bmod32\) and \(D\bmod16\) are constant. Thus all guards and all
Bad clauses are uniform for every remaining parameter value. F/EF/SF preserve affine form;
the corresponding guards guarantee every division is exact.

The checker also verifies that every non-Bad family remains in the existing Safe region
\(u>0,\ D\ge2,\ D\ne4\) for every residual parameter value. This is the finite symbolic
procedure implemented in
**im-results/agent33-429-24/branch29_parametric_signed_tree.js**.

## Certificate summary

All 30 rows below have zero open leaves. maxParameterPeriod is the largest cumulative
modulus used to split \(j\), not a sample count.

| \(r\bmod2048\) | affine families | Bad leaves | max depth | max parameter period |
|---:|---:|---:|---:|---:|
| 63 | 14 | 3 | 10 | 2 |
| 126 | 2 | 1 | 1 | 1 |
| 254 | 2 | 1 | 1 | 1 |
| 278 | 2 | 1 | 1 | 1 |
| 319 | 14 | 3 | 10 | 2 |
| 383 | 15 | 7 | 11 | 4 |
| 398 | 2 | 1 | 1 | 1 |
| 463 | 11 | 2 | 8 | 1 |
| 639 | 15 | 7 | 11 | 4 |
| 719 | 11 | 2 | 8 | 1 |
| 767 | 13 | 2 | 10 | 1 |
| 870 | 2 | 1 | 1 | 1 |
| 894 | 2 | 1 | 1 | 1 |
| 1023 | 24 | 13 | 14 | 16 |
| 1046 | 2 | 1 | 1 | 1 |
| 1071 | 11 | 2 | 9 | 1 |
| 1126 | 2 | 1 | 1 | 1 |
| 1174 | 2 | 1 | 1 | 1 |
| 1199 | 11 | 2 | 9 | 1 |
| 1231 | 11 | 2 | 8 | 1 |
| 1327 | 11 | 2 | 9 | 1 |
| 1382 | 2 | 1 | 1 | 1 |
| 1430 | 2 | 1 | 1 | 1 |
| 1599 | 14 | 3 | 10 | 2 |
| 1638 | 2 | 1 | 1 | 1 |
| 1678 | 2 | 1 | 1 | 1 |
| 1855 | 14 | 3 | 10 | 2 |
| 1934 | 2 | 1 | 1 | 1 |
| 1967 | 11 | 2 | 9 | 1 |
| 2046 | 2 | 1 | 1 | 1 |

Totals: 30 residue families, 230 affine-family nodes, 70 Bad terminal families,
183 non-Bad affine families checked against Safe, zero open families, maximum tree depth
14, and maximum cumulative parameter period 16.

## Interpretation and limitations

This is stronger than checking \(k<10^6\): it covers every \(j\ge0\) in each of the 30
affine residue families by exact modular partitioning. The coordinate map to the forced
first-F endpoint is exact. The remaining formal task is to encode this parametric block tree
as a Lean Closed certificate (expanding EF/SF into their two raw edges) and apply the
existing finite-precision source lift. Until that Lean connection is kernel-checked, treat
the 30-class closure as a reproducible symbolic computation, not a finished source
exclusion.

The family \(k\equiv2047\pmod{2048}\) remains open. Its increasing 2-adic valuation is
precisely why finite sampling or a fixed-depth parametric split is insufficient.

## Next research actions

1. Formalize the affine-family checker in Lean and prove that it constructs the existing
   Signed429.Closed tree for every parameter value.
2. Add the forced first F edge and invoke the existing branch-29 finite-precision lift.
3. Attack \(k\equiv2047\pmod{2048}\) separately, likely by induction on \(v_2(k+1)\).

Reproduce the symbolic computation by running Node on
**im-results/agent33-429-24/branch29_parametric_signed_tree.js**.
