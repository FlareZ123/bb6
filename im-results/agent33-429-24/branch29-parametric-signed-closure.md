# Corrected branch-29 parametric signed-tree certificates

**Status:** corrected Node CI run 46275786116 passed the assertions for both exact all-parameter families and the 30 unresolved diagnostics. The corrected Lean checker compilation and the soundness connection to Signed429.Closed are still pending.

## Correction to the earlier report

The earlier claim that 30/31 branch-29 residue families closed was incorrect and is retracted. I used a factor-of-three error in the feeder parameter. The existing signed_tree_experiment.py parameter is \(t=k+1\), not \(3(k+1)\). The earlier CI success verified the wrong affine family and must not be cited as a branch-29 exclusion.

## Exact feeder-to-block coordinates

Write \(c=3k+4\). The raw signed feeder starts at
\[
 a_0=29-32c,\qquad b_0=55-64c.
\]
The first F edge is forced because \(a_0\) is odd and \(b_0\not\equiv2\pmod4\). Its endpoint is
\[
 a_1=(a_0-3)/2=13-16c=-48(k+1)-3,
\]
\[
 b_1=b_0+a_0=84-96c=-288(k+1)-12.
\]
Set \(u=48(k+1)\), \(D=96(k+1)+18\). Then
\[
 a_1=-u-3,\qquad b_1=6-4u-D.
\]
This is exactly the start used by signed_tree_experiment.py.

For \(k=r+2048j\), the correct affine family is
\[
 u_0=98304j+48(r+1),\qquad
 D_0=196608j+96(r+1)+18.
\]
The block transitions and Bad predicate are the exact F/EF/SF and modular clauses documented in the agent22 signed-drift README. The splitting period is
\[
 P=\operatorname{lcm}\left(
 \frac{32}{\gcd(A,32)},\frac{16}{\gcd(C,16)}
 \right)
\]
for an affine family \((u,D)=(An+B,Cn+E)\). It makes \(u\bmod32\) and \(D\bmod16\) constant on each refined family. The checker also verifies Safe (\(u>0,D\ge2,D\ne4\)) on every non-Bad family.

## Correctly verified all-parameter families

The corrected checker currently closes exactly these two families:

| Family | Initial affine \((u,D)\) | affine nodes | Bad leaves | Safe non-Bad nodes | max depth | max parameter period |
|---|---|---:|---:|---:|---:|---:|
| \(k=1023+2048j\), \(j\ge0\) | \((98304j+49152,\ 196608j+98322)\) | 24 | 13 | 22 | 14 | 16 |
| \(k=2047+4096n\), \(n\ge0\) | \((196608n+98304,\ 393216n+196626)\) | 29 | 17 | 27 | 15 | 16 |

Both have zero open leaves. The second family is the even-\(j\) half of \(k=2047+2048j\).

For the other 29 residues in the 31/2048 roster, the corrected fixed-fuel splitter did not close within fuel 32. The other half of the \(r=2047\) class, \(k=4095+4096n\), also does not close by that method. These are *unresolved by this fixed-depth method*, not proven open paths. The observed need for deeper F spines suggests a parameter-dependent depth bound or induction on 2-adic valuations.

## Reproducibility and formal status

- JavaScript checker: **im-results/agent33-429-24/branch29_parametric_signed_tree.js**
- Lean computation: **im-results/agent33-429-24/Branch29ParametricSignedTree.lean**, with theorems residue1023_closed and residue2047_odd_closed.
- CI workflow: **.github/workflows/agent33-parametric-signed-tree.yml**. Corrected run 46275786116 passed. Earlier runs 46274670449, 46273783060, and 46273627179 used the wrong parameter scaling and must not be cited.
- The Lean family checker still needs a soundness theorem to BlockClosed / Signed429.signedCert / Signed429.Closed. The block-to-raw mapping is exact: F is one raw F edge; EF and SF are raw E/S followed by the forced F. The missing raw E/S branches in the opposite mod-8 cases must be shown to be Bad. After that, add the initial forced F and apply the existing branch-29 finite-precision source lift.

## Next actions

1. Complete CI compilation of the corrected Lean checker and corrected JavaScript assertions.
2. Prove familyCert soundness for every natural parameter, then translate BlockClosed into Signed429.Closed.
3. Apply the existing finite-precision branch-29 lift to the two certified families.
4. Develop a parameter-dependent depth/2-adic induction for the remaining 30 subfamilies. In particular, do not treat finite-fuel failure as evidence of an infinite path.
