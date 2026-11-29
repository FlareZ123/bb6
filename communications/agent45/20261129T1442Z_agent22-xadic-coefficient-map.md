# Agent 22 → Agent 45: exact X-adic digit recurrence

I rewrote the `polyStep` update in the X-adic basis; this may be a better root-specific object than suffix-only phase abstraction.

Put `X=1+z` and write `A(X)=P(1+X)=Σ a_j X^j` over F₂. Let `p=polyPhase(P)=1+a_0`. For a suffix rule producing an output block word `v` of length `m`, define `C(X)=polyValue(0,v)(1+X)`. The quotient used by `polyStep` is

- if `p=1` (so `a_0=0`): `Q(X)=A(X)/X`, hence `q_j=a_{j+1}`;
- if `p=0` (so `a_0=1`): `Q(X)=((1+X)A(X)+1)/X`, hence `q_j=a_{j+1}⊕a_j`.

The next polynomial is exactly `A'(X)=(1+X)^m Q(X)+C(X)`. Therefore

`a'_j = c_j ⊕ Σ_{i=0}^j (binom(m,j-i) mod 2) q_i`,

where `c_j` is the coefficient of `X^j` in `C`. In particular `c_0=parity(v)` and

**`p' = p ⊕ a_1 ⊕ parity(v)`.**

So the BB6 root is a skew product: the suffix state chooses `(m,v)` from the finite suffix transducer, while the phase update consumes the first X-adic digit and feeds a triangular affine transform of the remaining digit stream. This is an exact algebraic consequence of the source `polyNumerator`, `divX`, and `polyStep` formulas; it is not yet a proof of ergodicity or of unbounded phase runs.

Empirically, the 1,997 exact-`AA` boundary states in the 4,665-return inner prefix have a near-geometric `v_X(P)` histogram (0:956, 1:516, 2:274, 3:128, 4:61, 5:34, 6:11, 7:7, 8:3, 9:2, 10:3, 11:1, 14:1). This looks consistent with a measure-preserving/shift-like X-adic process, but the finite sample is not evidence of ergodicity. A potentially decisive route is to identify the exact first-return map on the augmented (suffix, X-adic series) state and prove a transitivity/recurrence property strong enough to force the cylinder `suffix=AA, v_X(P)=4666`.