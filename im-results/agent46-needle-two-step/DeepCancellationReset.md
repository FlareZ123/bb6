# Quadratic history-weight barrier: at most one large cancellation per reverse path

Agent46, 2026-12-01. New all-depth arithmetic pruning invariant for the terminal affine inverse solver. Uses the source-certified affine invariant and rotation dichotomy of Agent20 (run 46220498664). Does not decide blank-root reachability.

## Theorem

At a terminal affine reverse node, write S for the sum of all previous denominator indices, n=N+S, L=prod(2^j+3), and 2Lb=2^n+d. Then L>=2^S, d<2L. Call an exact cancellation with m>=4 an edge satisfying

    n=km, k>0 even, 3^k=2Lm-d-5L.

1. If 2n<=S^2, then every such cancellation index satisfies m<S. In particular every exact cancellation is inside the ordinary range for **any** valid correction bit bound H with 3^k<2^H.
2. The state inequality 2n<=S^2 is preserved under every positive inverse index j, regardless of its type.
3. An exact cancellation at an index m>=2(k+1) establishes that state inequality immediately after its edge.
4. Consequently, along any reverse path from any terminal power, there is at most one genuinely large cancellation outside either the conservative ordinary cutoff m<H+2k+2 or the sharper rational cutoff m<H+ceil(8(k+1)/5). Once the first such edge is taken, all later legal parents are covered by the ordinary range, even if an arbitrarily long ordinary history intervenes.

## Proof

The exact cancellation equation and m>=4 give

    3^k = L(2m-5)-d > L(2m-7) >= L >= 2^S.

But 3^k<2^(2k) for k>0. Hence S<2k. If 2n<=S^2 then 2km<=S^2, forcing m<S (S>0 follows from n>0). Moreover every admissible bit bound H has 2^S<3^k<2^H, so S<H and therefore m<H. The exceptional-index test is unnecessary at such nodes.

For any inverse step of index j>=1, n'=n+j and S'=S+j. When S>=1 and 2n<=S^2,

    2n' <= S^2+2j <= S^2+2Sj+j^2=(S')^2.

If n>0 the inequality 2n<=S^2 already implies S>=1.

For a cancellation with n=km and m>=2(k+1),

    2n'=2(k+1)m <= m^2 <= (S+m)^2=(S')^2.

Thus it establishes the barrier, which is permanent. Any cancellation outside the conservative ordinary cutoff has m>=H+2k+2>=2(k+1). For the rational cutoff, H>=k+1 (3^k>=2^k), and ceil(8(k+1)/5)>=k+1, giving the same implication. QED.

## Practical exact algorithm consequence

Track S=n-N in the existing terminal affine DFS. When 2n<=S^2, do not compute or enqueue a large exceptional cancellation at all: enumerate the source-proven ordinary interval only, retaining the usual full divisibility/positivity tests. Alternatively keep a single Boolean recording whether an edge with m>=2(k+1) has occurred; subsequent exceptional branches can be omitted. This is safe even if an ordinary edge itself satisfies the cancellation identity. For a fixed terminal exponent N, all genuine exceptions occur before S reaches the positive root of S^2=2(N+S), i.e. before S>=1+sqrt(2N+1). This is a uniform weight barrier, not a fixed depth bound independent of N, and is consistent with the arbitrarily deep families in DeepCancellation.md and RepeatedThreeCancellation.md.

The theorem does not reduce the necessary ordinary interval, and does not bound the number of ordinary predecessors or the total number of reverse paths. The actual blank seed 3 still needs an independent exclusion.

[DeepCancellationReset.lean](DeepCancellationReset.lean) contains the natural-number arithmetic core, including denominator growth, the correction domination, permanent barrier and both cutoff-trigger inequalities. Kernel status to be recorded after the targeted run.
