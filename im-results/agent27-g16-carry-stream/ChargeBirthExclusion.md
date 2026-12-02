# Birth records exclude whole intervals of power exponents

**Paper-level consequence of exact extinction and relaxed flux.** This connects the charge criterion to the existing first-live-depth certificates, rather than needing an independent scalar inverse search for every exponent.

Let P be a finite relaxed word, D its least empty depth, A its total charge, and append mass a+2 for a>=1. Let B=a+A>0 and m=v2(B). The exact rank-one propagation theorem gives

    T^j(P++[a+2]) = []  iff  j>=D and 2^j does not divide B.

Indeed below D the original prefix is nonempty, and at/above D its lift is empty; the extended lift is then a singleton iff the scalar survives j even tests. Thus the new least empty depth is exactly max(D,m+1), irrespective of a hypothetical earlier first-six. This is the candidate AppendExtinction.lean, relying only on the already source-accepted AppendHazard.lean.

A second useful fact holds in the entire relaxed domain: if B=2^e then e>=D. For D=0 this is trivial. For D>0, the nonempty last layer T^(D-1)(P) has positive terminal state by the min-three flux lemma. Its charge contributes at least 2^(D-1) to A. Since a>=1, B>2^(D-1), proving e>=D. The stronger already accepted safe-good result gives e>=D+2, but the relaxed result is valid even after hypothetical failure.

For the authentic root W_k, write D_k for least empty depth and F(k)=62+A(W_k). Then

    D_(k+1)=max(D_k,1+v2(F(k))).
    D_k=max(D_0,1+max_{i<k} v2(F(i)))  (with empty maximum ignored).

Any power equality is therefore at a **strict record of the valuation** (at least D_k), not merely at an arbitrary large charge. More strongly, suppose a particular adjacent pair has a certified depth jump D_k=D, D_(k+1)=m+1>D. Then every exponent e in the interval D<=e<m is globally excluded from F's entire range. For i<k, a power equality F(i)=2^e would force D_(i+1)>=e+1>D, contradicting monotone depth. For i>k, any equality requires e>=D_i>=m+1. At i=k itself v2(F(k))=m, so e<m is impossible. The endpoint exponent m is excluded as well if the odd part F(k)/2^m exceeds 1; otherwise the pair gives a real arithmetic equality.

This is a way to turn an existing exact adjacent depth-birth certificate into global exclusions for every exponent in its jump interval, with only one additional arithmetic evaluation at the birth. It does not depend on comparing magnitudes across an entire prefix horizon and does not require the monotonicity of A, only its exact lower bound at the last nonempty layer. Future proof-carrying searches should record the full valuation of the scalar, or equivalently the exact singleton's residual centered mass after the shorter word extinguishes. That identifies the entire interval automatically.

The asymptotic dichotomy in ChargeAsymptotics.md shows additionally that bounded v2(F(k)) on all k is equivalent to a finite silent tower for the periodic authentic driver. If no silent layer exists, the valuations are unbounded; hence a fixed global dyadic valuation ceiling cannot be an all-depth invariant in that case. Unbounded valuation does not imply a power equality: the odd part is the essential remaining obstruction.

No unconditional G16 verdict or new numerical frontier is claimed.
