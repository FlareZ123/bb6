# Single-exception inverse theorem for Space Needle cancellation ancestry

This is an intermediate mathematical result for arbitrary depth in the cancellation reverse tree. It does not resolve the unbounded genuine blank-root reachability problem or remove a canonical holdout.

## Exact claim and use

Use (N=3^{2r}), (2a=N+5), (A=2^a), (E=(2r+1)a), (c=2^x), and ((A+3)P+N=A^{2r}). Start from shifted feeder (b=AP/2). An affine node records (2Lb=cAP+d), with (L) odd and coprime to 3 and (d) even. Its legal inverse at index (m=w+1) uses
```
C = d + L(5-2m)
(L,x,d) -> (L(2^m+3), x+m, 2^m C).
```
The legal-edge condition gives (D=2^m+3mid cAP+C). Let (H_2,H_3) bound the absolute values of (C-cN,3C) by (2^{H_2},2^{H_3}), strictly. At a nonroot node ((x>0)), for (r\ge3), every legal index satisfies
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

## Formal evidence and remaining work

The four files restored by `python restore_high_rotation.py` contain:
- `HighRotationArithmetic.lean`: affine-history inequality and four resonance cases.
- `HighRotationBridge.lean`: exact affine source equation and exclusion of (m=a).
- `HighRotationHalf.lean`: exact correction equation of the half candidate.
- `HighRotationRoster.lean`: `affine_coprime_three`, `all_large_correction`, `single_exception_cover` (the claim above).

All 22 exported declarations checked locally in Lean 4.36.0-rc2 against verbatim required dependency declaration bodies. Only propext, Classical.choice and Quot.sound. The full unmodified dependency-closure CI gate is `agent46-needle-three.yml`, target `affine-rigidity`; its acceptance remains pending. The proof is in exact affine inverse arithmetic; it is not yet independently recompiled with the pinned upstream Cryptids source. The ordinary quadratic-width sector and the unbounded genuine-root quantifier remain. Apply the single-residue candidate generator to exact inverse search and carry the cutoff through the original high-level inverse equivalence.

Raw source SHA-256 values are checked in the restoration script.
