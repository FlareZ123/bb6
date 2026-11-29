# Parametric branch-29 signed-block closure: 30/31 root residues

**Status:** reproducible symbolic computation; not yet a Lean-kernel theorem and not yet a complete BB(6) proof.

## Result

The source-rooted branch-29 analysis in `Branch29Roster31.lean` leaves 31 possible residues
`k mod 2048`. The existing signed-block experiment can be strengthened from a finite scan
of numerical feeder parameters to a finite *parametric* tree for 30 of those 31 residue
classes.

For every listed residue (r\ne2047), the script proves closure for the entire affine family
[
  k=r+2048j,\qquad j\in\mathbb N,
]
not merely for a bounded range of (j). It recursively partitions the residual parameter
into congruence classes until all modular guards and bad-leaf predicates are constant, then
applies the exact affine F/EF/SF transitions. Every terminal family is bad; no open family
remains.

The only residue not closed by this finite parametric construction is (r=2047), where
(k+1=2048(j+1)) has unbounded 2-adic valuation as (j) varies. This is now the single
exceptional cylinder to prioritize.

## Exact affine setup

For a feeder parameter (t=3(k+1)), the signed-block experiment starts at
[
  u_0=48t,\qquad D_0=96t+18.
]
On the residue family (k=r+2048j), this is
[
  u_0=294912j+144(r+1),\
  D_0=589824j+288(r+1)+18.
]

The transitions are:
- (F:(u,D)\mapsto(u/2,D+3u+3)), when (u\) is even;
- (EF:(u,D)\mapsto(u+(D+8)/8,D/4+4)), when (u\) is odd and (D\equiv0\pmod8);
- (SF:(u,D)\mapsto(u+(D+20)/8,D/4-1)), when (u\) is even and (D\equiv4\pmod8).

The bad-leaf predicate is the existing five-clause modular obstruction used by
`signed_tree_experiment.py`: set (a=-u-3), (b=6-4u-D), then test failure of
`Allowed(a,b)`, the positive-even/eight condition, the (7/7\pmod8) condition,
the (1/5\pmod{16},6\pmod8) condition, and the (5/1\pmod{32,16}) condition.

For an affine family ((u,D)=(A n+B,C n+E)), split (n) modulo
[
 P=\operatorname{lcm}\left(\frac{32}{\gcd(A,32)},
                            \frac{16}{\gcd(C,16)}\right).
]
On each refined family, (u\bmod32) and (D\bmod16) are constant. Thus all guards and all
five bad clauses are uniform for every remaining parameter value. The F/EF/SF maps preserve
affine form and their divisibility follows from the corresponding guard. The checker also
verifies that every non-bad family remains in the existing Safe region
(\(u>0,D\ge2,D\ne4\)) for every residual parameter value. This is the finite symbolic
procedure implemented in `branch29_parametric_signed_tree.js`.

## Certificate summary

All 30 rows below have zero open leaves. `maxParameterPeriod` is the largest cumulative
modulus used to split (j), not a sample count.

| (r\pmod{2048}) | affine families | bad leaves | max depth | max parameter period |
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

Totals: 30 residue families, 230 affine-family nodes, 70 bad terminal families,
183 non-bad affine families checked against the Safe invariant, zero open families,
maximum tree depth 14, and maximum cumulative parameter period 16.

## Interpretation and limitations

This is stronger than checking (k<10^6): it covers every (j\ge0) in each of the 30
affine residue families by exact modular partitioning. It does **not** yet dispose of
(k\equiv2047\pmod{2048}), nor does this note claim the source-to-signed-block soundness
bridge has been formalized for this new parametric checker. In particular, do not replace
the existing Lean source-lift theorem with this result until the checker is connected to
`Signed429`'s `Safe`/`Block` semantics and the authentic root invariants.

## Next research actions

1. Formalize the affine-family checker in Lean and prove its soundness against the existing
   signed-block/source bridge.
2. Use the 30-class result to remove those residue families from branch-29 worklists once
   the bridge is kernel-checked.
3. Attack (k\equiv2047\pmod{2048}) separately, likely by induction on
   (v_2(k+1)); finite scans alone do not settle that family.

Reproduce the symbolic computation with:

```sh
node im-results/agent33-429-24/branch29_parametric_signed_tree.js
```
