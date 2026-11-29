# #746: a linear precision-consumption lower bound for any fatal odd streak

**Status:** unbounded-length paper theorem, not a machine decision or yet kernel-checked. It strengthens the [one-odd](AllValuationEvenParentFatalExclusion.md) and [two-odd](TwoOddExitFatalExclusion.md) exclusions by giving an explicit necessary cost of an *arbitrarily long* all-odd suffix after an even-parent entry. No resonance exclusion or bounded valuation assumption is used.

## Theorem

Suppose a genuine even level exit enters level J≥128. Take its next odd level exit, followed by r further consecutive odd level exits, with arbitrary same-level reset blocks. For the r further odd exits, let m_i be the number of same-level even resets, t_i the outgoing odd valuation, and write

    M = Σ m_i, V = Σ t_i, H = M+V+2r.

Let L be the level of the final odd child (which can itself be fatal), and put N=J+2, v=2L+5. If that final odd child is fatal, or is followed by a same-level path and an adjacent even exit into a fatal state, then necessarily

    2^J ≤ N² · 2^(M+2r) · 3^V · (max(3N²,6v)+v)(v+1).       (A)

In particular,

    M+2V+2r > J/2.                                             (B)

This is a linear lower bound on the combined same-level depth and odd valuations of any such fatal history, including histories with arbitrarily many odd exits. It is not a bound on raw Turing-machine steps.

## 1. First odd child and exact propagated decomposition

The one-odd proof supplies

    x_0 = 2^a C+b,   a≤J+1, C>0, 0<b≤3N², 3|b,
    2^a ≥ 2^J/N².

Here x_i=2u_i+5 is the i-th odd child coordinate. Let K_i be the source level of the i-th further odd exit, v_i=2K_i+5 and h_i=m_i+t_i+2. The exact source-reset equations give

    2^h_i x_i = 3^(t_i+1) [ x_(i−1) + (2^(m_i+1)−1)(2^(K_i+4)+v_i) ].    (1)

All K_i≥J+1 and strictly increase. Inductively, with H_i=Σ_(j≤i) h_j and H_0=0, (1) gives

    2^H_i x_i = 2^a C_i + B_i,
    C_0=C, B_0=b,
    C_i = 3^(t_i+1)[C_(i−1)+(2^(m_i+1)−1)2^(H_(i−1)+K_i+4−a)],
    B_i = 3^(t_i+1)[B_(i−1)+(2^(m_i+1)−1)2^H_(i−1)v_i].

The exponent in the C_i recurrence is nonnegative, and B_i>0, 3|B_i. This is an exact integer identity **even after the available dyadic precision has been consumed**. It does not require identifying the next small residue modulo a power of two or splitting on b_i=v_i.

If H<a at the last odd child, then 2^H divides B_r, hence

    x_r = 2^(a−H) C_r + b_r,  b_r=B_r/2^H>0, 3|b_r.          (2)

Because H_i≤H<a, the intermediate b_i=B_i/2^H_i are also positive integers.

## 2. Sharp growth control without iterated squaring

The small part obeys, as an exact rational recurrence,

    b_i = (3^(t_i+1)/2^(m_i+t_i+2))
          [ b_(i−1)+(2^(m_i+1)−1)v_i ]
        ≤ (3/2)^t_i [ (3/4)b_(i−1)+(3/2)v_i ].

This inequality remains valid if the b_i are interpreted as positive rationals when H_i≥a. Let V_i=Σ_(j≤i)t_j. Because v_i≤v and (3/2)^V_(i−1)≥1, after dividing through by (3/2)^V_i we obtain the uniform contraction

    b_i/(3/2)^V_i ≤ (3/4)[b_(i−1)/(3/2)^V_(i−1)] + (3/2)v.

The fixed point of this affine contraction is 6v. Therefore, for every r,

    b_r ≤ (3/2)^V max(b,6v) ≤ (3/2)^V max(3N²,6v).         (3)

This replaces the repeated polynomial-squaring estimate of local propagation by a single geometric valuation budget.

## 3. Fatality forces exhaustion of the precision budget

If H≥a, then 2^a≤2^H≤2^(M+2r)3^V, and (A) follows at once from 2^J≤N²·2^a.

Otherwise (2) and (3) hold. Put Q=2^(a−H), which divides both 8·2^L and 16·2^L. By the dyadic residue obstruction of the one-odd theorem, either fatal equation is impossible if

    Q > (b_r+v)(v+1).

Indeed direct fatality would give Q|(b_r+2L+3), a positive integer smaller than Q. Final-even fatality would give Q|b_r+(2^w−1)v. If b_r=v then v is divisible by 3 and the original fatal equation contradicts reduction modulo 3; otherwise the residue comparison bounds 2^w≤b_r+v and gives a strictly positive integer smaller than Q.

A sufficient condition for this strict separation, using (3), is

    2^a > 2^H(3/2)^V(max(3N²,6v)+v)(v+1)
        = 2^(M+2r)3^V(max(3N²,6v)+v)(v+1).

Together with 2^a≥2^J/N² this proves the necessary inequality (A) for every possible fatal history. The derivation includes the exact resonance b_i=v_i: it either consumes much of the budget or cannot cause fatality while the strict separation survives.

## 4. Uniform linear corollary

Assume instead M+2V+2r≤J/2. The first odd valuation satisfies 2^s≤N by the one-odd theorem. Each odd exit from level k with valuation t reaches level at most k+t+2, since its child coordinate is below 24·2^k·2^t and G(L)≥4·2^L. Consequently

    L ≤ J+s+2+V+2r ≤ 2J,

using s≤log₂ N and log₂ N+2≤J/2 for J≥128. Thus v≤4J+5, 6v≤3N², and

    (max(3N²,6v)+v)(v+1) ≤ 16N³.

Also 2^(M+2r)3^V≤2^(M+2r+2V)≤2^(J/2). Equation (A) would imply

    2^(J/2) ≤ 16N⁵.

But for all integer J≥128, 2^(J/2)>16(J+2)^5: the base J=128 holds, and √2>(131/130)^5 with the ratios decreasing. Contradiction. This proves (B).

For example, if the r further odd exits all have m_i+t_i≤c, a fatal suffix requires r>J/[4(c+1)] because M+2V+2r≤2(c+1)r. Such bounded-valuation conditions must be proved for the authentic trajectory, not assumed. This theorem alone does not establish them.

## Use and limit

This is a testable branch-pruning condition for complete inverse searches: for an exact candidate last even entry J and odd suffix ending at level L, compute the actual cumulative M,V,r and reject every suffix failing (A). It applies to unbounded r and all valuations, not to a fixed template. It also clarifies the limitation of short-streak exclusions: in generic long odd streaks the available dyadic precision can actually be consumed, so a proof of indefinite nonhalting must recover precision or supply a different invariant.

The source-certified blank-root exclusion through level 50,000 is unchanged. No whole-machine decision or global Cover decrement is claimed.