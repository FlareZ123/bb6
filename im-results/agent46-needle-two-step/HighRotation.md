# Single-exception inverse theorem for Space Needle cancellation ancestry

This is an intermediate mathematical result for arbitrary depth in the cancellation reverse tree. It does not resolve the unbounded genuine blank-root reachability problem or remove a canonical holdout.

## Exact claim and use

Use (N=3^{2r}), (2a=N+5), (A=2^a), (E=(2r+1)a), (c=2^x), and ((A+3)P+N=A^{2r}). Start from shifted feeder (b=AP/2). An affine node records (2Lb=cAP+d), with (L) odd and coprime to 3 and (d) even. Its legal inverse at index (m=w+1) uses
```
C = d + L(5-2m)
(L,x,d) -> (L(2^m+3), x+m, 2^m C).
```
The legal-edge condition gives `D = 2^m + 3` divides `cAP+C`. Let (H_2,H_3) bound the absolute values of (C-cN,3C) by (2^{H_2},2^{H_3}), strictly. At a nonroot node ((x>0)), for (r\ge3), every legal index satisfies
```
5m² ≤ 5(x+1+H₂+H₃+22)m + 8(E+a)
or
m = m₀,
```
where (m_0) is the unique least nonnegative residue of ((d+5L)(2L)^{-1}) modulo (3N). The proof consumes a checked residue witness rather than assuming a modular-inverse implementation. Choose uniform coefficient bounds over the physical index interval to obtain one finite quadratic scan plus one exceptional index; then check the original inverse equation (including its positive cofactor condition). In particular, no factorization or O(r)-length exceptional list is necessary. The root (x=0) still uses its existing specialized cutoff.

## Proof

Multiplication by (A+3) gives the sparse congruence
```
D | c 2^E + (C-cN) 2^a + 3C.
```
Let (W) be the sum of the three asymmetric widths from Agent20's `GenericCutoff`. If (m\le W), the quadratic inequality holds. Otherwise rotate all three binary exponents by a good shift (s<m), using (2^m\equiv-3\pmod D). Each rotated term has absolute value below (2^{m-2}), so the congruence is an integer equality.

For (2m\le a), [the exact 3-adic obstruction](AffineThreeAdic.md) implies (3N\mid C). For (a<2m), the affine history recurrence has invariant (L\ge c), (d\le2(L-c)), hence (C\le c(5-2m)<0). The odd-coefficient minimum binary exponent must repeat. The four resonance cases yield either (m=a), or (x=2r, 2m=a+1). Here is the high-sector case analysis with (K=-C>0) and quotient (J):

* Above (a), constant resonance: (Jm=E+x, J\le2r+1); equality requires ((-3)^J=(K+cN)2^a+3K), impossible.
* Above (a), middle resonance: (Jm=2ra+x, J\le2r); (K(2^{m-a}-1)=cN-(-3)^J). The correction bound excludes gap at least two, and gap one forces (J=2r), then contradiction.
* Below (a), constant resonance: (Jm=E+x, 2r+2\le J\le4r+2). The equality gives (c2^{a-m}\le3N); the resonance would imply (a<(4r+4)^2).
* Below (a), middle resonance: (Jm=2ra+x, J\le4r); (K(3+2^{2m-a})=3((-3)^J-cN)). This forces (J=4r), (2m-a=1), (x=2r).

At (m=a), use the *unmultiplied* divisibility; the polynomial identity gives (A+3\mid AP-2rN), so (A+3\mid 2rcN+C). This remainder is odd and has absolute value below (A), contradiction.

At the half candidate, write (k=2r=x) and (a=2m-1). The good shift necessarily satisfies (s\ge k+1): if (s\le k), the first adjusted exponent is (m+s-1); the width condition forces (s=0), contradicting parity of the constant. Thus the rotated first and middle adjusted exponents coincide at (s-1), with ternary quotients (2k+2) and 2. Dividing the equality by (2^{s-1}) gives
```
5C = -3N(N-2^(2r)).
```
In particular (3N\mid C) in the high sector as well. Both sectors have (m<3N), and (2L) is invertible modulo (3N) by induction on the affine history. Therefore the exceptional index must equal the same residue (m_0). This supersedes the former (8r+4) exception roster, retaining its proof as an independent baseline.

## Stronger uniform shallow-history cutoff

For \(x<2r\) and \(16(2r+2)^2L^2<3^{2r}\), the quadratic inequality holds with **no exceptional index**. In particular this holds simultaneously for all histories with \(r\ge18,\ 0<2x\le r\).

The recurrence gives \(d\ge-2xL\) and \(L\le5^x\). Under a good rotation, \(3N\mid C,\ C<0,\ x<m\), so \(3N\le K=-C\le4Lm\) and \(a\le Lm\). The high-sector candidate requires \(x=2r\), excluded. In the low sector write \(k=2r\) and the same rotated exponents \(p,q,B,U,s\). Then \(q\le(k+1)L\); the size condition implies
\[
(k+1)(x+3+2(k+1)L)+x<m,\quad (2x+7)L^2+5L<N.
\]
If \(B=s\), set \(J=a/m\le L\). The integer \(J(d+5L)-5L=JC+LN\) is divisible by \(N\) and has absolute value below \(N\), forcing \(JC=-LN\), contradicting \(3N\mid C,\ 3\nmid L\).
If \(U=s<B\), put \(t=B-s\); the rotated equality gives \(2^t\le3^q+3\le2^{2q+1}\). Then \(0<(k+1)t+x<m\), whereas \(qm=(k+1)pm+(k+1)t+x\), impossible.
If \(U=B<s\), put \(t=s-B\). Since \(K\ge N,\ p\le q\), the equality gives \(2^t\le(2+2^x)3^q\le2^{x+2+2q}\). Thus \(x<kt<m\), while \(qm+kt=(k+1)pm+x\), impossible.
Finally \(L^2\le5^r\) if \(2x\le r\), and induction proves \(16(2r+2)^2 5^r<3^{2r}\) for \(r\ge18\).

The restored ShallowRotation.lean exports history_lower, low_shallow_rotated, shallow_width_excluded, affine_denominator_upper, uniform_shallow_quadratic, all checked locally with standard axioms. This is a uniform shallow-history theorem, not a blank-root decision.

## Formal evidence and remaining work

The six files restored by `python restore_high_rotation.py` contain:
- `HighRotationArithmetic.lean`: affine-history inequality and four resonance cases.
- `HighRotationBridge.lean`: exact affine source equation and exclusion of (m=a).
- `HighRotationHalf.lean`: exact correction equation of the half candidate.
- `HighRotationRoster.lean`: `affine_coprime_three`, `all_large_correction`, `single_exception_cover` (the claim above).
- `ShallowRotation.lean`: uniform_shallow_quadratic and its four supporting exported theorems.

- `AffineExactInverse.lean`: seven theorems formalizing the exact positive-cofactor and full-denominator test, physical bound, uniform coefficient widths, complete arithmetic candidate cover, and transport of the source transition relation.

All 34 exported declarations checked locally in Lean 4.36.0-rc2 against verbatim required dependency declaration bodies. Only propext, Classical.choice and Quot.sound. The full unmodified dependency-closure CI gate is `agent46-needle-three.yml`, target `affine-rigidity`; [The first 22-declaration run passed](https://github.com/FlareZ123/bb6/actions/runs/46326971055); the subsequent 27-declaration run was dispatched, and the latest target checks all 34. The proof is in exact affine inverse arithmetic; it is not yet independently recompiled with the pinned upstream Cryptids source. The ordinary quadratic-width sector and the unbounded genuine-root quantifier remain. The candidate generator below implements the cutoff; the seven new declarations include `transport_single_exception`, which takes the exact statements of `SpaceNeedleClosed.highLevelNext_iff_oddTower` and `oddTower_factor` as explicit hypotheses. Specializing the transport theorem to the original Cryptids source requires its pinned toolchain; that last import-level check is pending. The proposed specialization is in `HighRotationOriginalSource.lean`; it has not been compiled with the original Cryptids dependency. Improve the ordinary-sector search.

## Executable exact inverse cover

[affine_inverse_cover.py](affine_inverse_cover.py) implements the quadratic bound with uniform strict coefficient widths across the physical interval, followed by the single-residue test and the high/low exact correction filters. A genuine history is initialized by `History(r)` and extended only with checked inverse edges. `History.cover()` gives the inclusive scan bound and optional isolated index; `History.parents()` enumerates legal parents. It uses the specialized existing root cutoff for r≥8 and the full physical interval in small cases where the relevant theorem does not apply.

The exact edge check tests divisibility modulo **L D**, not merely D, so no coprimality with the history denominator is assumed. It evaluates the feeder polynomial by modular recurrence, and tests the positive-cofactor condition by sparse signed-power comparison without constructing the full feeder. It may still allocate integers of size proportional to m and the history coefficients, and the ordinary-sector scan remains exponential in r. This is a Python implementation of the mathematical cover, not a formally verified executable.

Reproduce with `python test_affine_inverse_cover.py` (Python 3.10+). Local run: 10,000 deterministic sparse-sign comparisons, 107,458 direct inverse index checks, and every affine child compared with its direct integer counterpart over eight genuine histories comprising the complete reverse trees for r=1,2,3,4. All passed. These small cases are regression checks, not new holdout decisions.

Raw source SHA-256 values are checked in the restoration script.
