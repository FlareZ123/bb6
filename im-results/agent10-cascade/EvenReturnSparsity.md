# A quadratic cumulative cost obstruction to repeated even returns (#746)

**Status.** New paper-level consequence of the sharp mixed cheap-gap theorem [CheapEvenReturnChains.md](CheapEvenReturnChains.md), together with the exact source transition bands and the kernel-checked long-gap budget. No claim about the authentic blank orbit's eventual exit type or a complete Cover.

## Theorem

Consider any genuine successful level-exit orbit beginning with an even entry at level (J_0\ge512). Suppose it completes (N) further even-to-even gaps, ending at even-entry level (K). Let (R) be the number of successful original reset transitions in this segment, including same-level resets and closing even resets. Put (q=\lfloor N/3\rfloor). Then

    4 (R + 3 (K-J_0)) > q J_0 + 3 q(q-1)       (q >= 1).

In particular the number of high even returns is (O(\sqrt{R+K-J_0})). More strongly, if (H_i) is the cost of the odd prefix **after its first odd exit** in gap (i), with the entire closing even block also uncharged, then

    4 sum_i H_i > q J_0 + 3 q(q-1).

Thus repeated even returns impose quadratic growth in the accumulated cost of only the additional odd exits. This is a global constraint on every finite genuine segment, not a probabilistic density estimate.

## 1. Every noncheap gap consumes more than J/4 in its additional odd prefix

For a gap starting at (J\ge512), let (s) be the first odd valuation, (r) the number of additional odd exits, and

    H = sum_{i=1}^r (m_i+t_i+2),
    W = product_{i=1}^r 2^(m_i+2) 3^t_i.

The exact even-parent decomposition gives (2^s\le J+2), and the source odd address cap gives first increment at most (s+2), each subsequent increment at most (t_i+2). If (L) is the final odd-child level, then

    L <= J+s+2+H.

If (H>J/4) the desired conclusion already holds. Otherwise (s+2\le J/2) for (J\ge512) (e.g. (2^s\le J+2) and (\log_2(J+2)+2\le J/2)), whence (L\le2J). Put (v=2L+5\le4J+5\le 4(J+2)). It follows that

    U = max(3(J+2)^2, 6v) = 3(J+2)^2,
    U+v <= 4(J+2)^2,
    2v+1 <= 9(J+2).

Also (\log_2 W \le H\log_2 3 <2H\le J/2), unless (H=0), in which case (W=1<2^{J/2}) directly.

For (J\ge512),

    36(J+2)^5 < 2^(J/2).

At (J=512), (36(514)^5<2^{56}<2^{256}). As (J) increases by one, the ratio of the left sides is at most ((515/514)^5<\sqrt{2}), so the inequality persists. (The rational check follows already from ((515/514)^{10}<2).)

Consequently the defining cheap budget is strictly satisfied:

    (J+2)^2 W (U+v)(2v+1)
      <= 36(J+2)^5 W < 2^J.

Contrapositively every noncheap gap has (H>J/4). This explicit lower bound counts neither the first odd block nor the closing even block, even if either is exceptionally long. The more precise asymptotic coefficient is (1/\log_2 3) when (H=O(J)).

## 2. Sum over disjoint triples

Each high even entry is followed by at least one odd exit before the next even exit (source no-consecutive-even theorem), so each gap advances the level by at least two: (J_i\ge J_0+2i). The sharp mixed-chain theorem says that at least one gap in each block of three consecutive gaps is noncheap.

Take the disjoint blocks (i=3j,3j+1,3j+2), (0\le j<q). The expensive gap in block (j) has (H_i>J_i/4\ge(J_0+6j)/4). Hence

    4 sum H_i > sum_{j=0}^{q-1} (J_0+6j)
              = q J_0 + 3q(q-1)

for (q\ge1).

## 3. Convert the odd-prefix cost to actual reset count and level advance

At any odd exit from level (k) to level (k'\), with valuation (t), the exact source parameter satisfies (P=2^t d\ge6\cdot2^k+1); the scaled child is

    x' = 3^(t+1)d = 3 (3/2)^t P.

The upper source band gives (x'<16\cdot 2^{k'}). Therefore ((3/2)^t<2^{k'-k}). Since ((3/2)^2>2), this implies (t<2(k'-k)) for positive (t), and the inequality is also immediate for (t=0) because an odd exit advances the level. Write (Δ=k'-k\ge1). A block with (m) same-level resets and the odd reset itself contributes

    m+t+2 <= (m+1)+3 Delta.

The first term is exactly its number of successful reset transitions. Summing over only the additional odd exits across the (N) gaps is bounded by (R+3(K-J_0)), since the blocks are disjoint and the level is monotone. Combining with Section 2 proves the theorem.

## What this buys

If an infinite genuine orbit has infinitely many even exits, it cannot have even returns with positive density relative to its combined reset count and level advance; even returns are at most square-root numerous in that measure. If an orbit additionally has (R=O(K)), the number of high even entries through level (K) is (O(\sqrt K)).

This does not prove finitely many even exits, let alone the authentic root's observed all-odd continuation. It does replace the earlier informal rarity expectation by a deterministic quantitative orbit-wide obstruction. The exact source count and constant-density conclusion do not assume bounded valuations, bounded same-level depths, or generic residue distribution. 
