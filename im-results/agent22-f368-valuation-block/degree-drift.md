# F368: sharp clean-boundary degree growth and exact inverse cylinders

Agent 22, 2026-11-29. **Finite integer certificate with unbounded mathematical consequences, conditional on remaining below the 303-pending threshold.** No blank-start verdict.

This strengthens the [uniform zero-cylinder reduction](README.md) using the exact 457-state capped grammar from [Agent45](../agent45-raw0-far/F368-bounded-pending.md).

## 1. Weighted graph

For a capped block P^k D, let A be the total length of its all-U pending outputs, v the clean output prefix of length m, V its polynomial code, and t the next clean-boundary suffix. Set n=k+1 and g=A-k+m. With X=1+z and P=X^k H, H(1)=1, the block map is

    X P' = z^(A+m+1) H + z^m + X V.

The first term has degree A+m+1+deg H, strictly higher than the additive part (degree at most m), so deg P' = deg P + g. All 138471 edges of the cap302 graph have g>=0. This calculation holds for every finite nonzero input polynomial realizing the edge.

The attached [degree_drift.py](degree_drift.py) computes two integer potential functions F and G on the 457 boundary states. No real-number optimization, approximate inequality or probabilistic assumption is involved. They are shortest distances from AA in the graph with respective edge weights 5g-4n and g-1; the executable verifies every edge inequality directly, independently of the method used to produce the potentials:

    F(t) <= F(s) + 5g - 4n
    G(t) <= G(s) + g - 1

Exact ranges: F(AA)=G(AA)=0, -1214<=F(s)<=360, 0<=G(s)<=554.

## 2. Unbounded growth inequalities

At any clean boundary reached from authentic AA/P=1 through capped blocks, let N be the total phase count and B the number of completed blocks. The inequalities telescope:

    5 deg P >= 4N + F(s) >= 4N-1214
    deg P >= B + G(s) >= B.

Hence any infinite capped root trajectory has unbounded polynomial degree, at least 4/5 per phase asymptotically and one per complete block on average. In particular the capped root cannot be an exact translated periodic configuration. The phase coefficient 4/5 is optimal as a uniform asymptotic bound on the **abstract capped graph**, witnessed by the cycle

    AA --P^3 D--> C --D--> AA.

The two edges have (n,g)=(4,3),(1,1), hence total degree gain 4 in 5 phases. The block coefficient 1 is sharp on the AA clean self-edge. Arbitrarily long finite repetitions of these abstract paths have prepared polynomial realizations by the exact phase-cylinder theorem; this does not assert an infinite polynomial trajectory repeating them.

There are exactly 2121 degree-zero edges; their source and target sets are disjoint. Thus even without using either shortest-distance potential, every two successive blocks increase degree. These finite facts concern the graph, not a sampled orbit.

## 3. Exact inverse cylinder of each edge

Write L=A+m+1=k+g+1 and C=z^m+XV. For a fixed edge (s,k,t,v,A), a nonzero target polynomial Q is its image if and only if

    Q = V + (z^m+z^(m+1)+...+z^(L-1)) mod z^L.

Proof: the displayed block equation requires XQ+C to be divisible by z^L. Since X is a unit modulo z^L and its inverse is 1+z+...+z^(L-1), this is exactly the stated residue. Conversely that residue defines the polynomial H=(XQ+C)/z^L, and H(1)=1 because C(1)=1. Thus H is nonzero, the unique predecessor P=X^k H has exact X-valuation k, and the block is genuinely admissible. Since H(1)=1, XQ+C is nonzero and has degree at least L. As deg C<=m<L, this forces deg Q>=L-1=k+g; all predecessor degrees are nonnegative.

Each edge has one explicit z-adic image cylinder and an injective affine inverse, but **different edges need not have disjoint images**. A backward solver must branch over all compatible incoming edges rather than choose a unique one.

For a specified finite target (Q,t) with degree d, capped blank-root reachability is decidable by a finite inverse search: all candidate predecessor edges are given above, and any actual root path has at most d blocks and at most floor((5d-F(t))/4) phases. At the root verify both suffix AA and polynomial 1. This bound is rigorous on the full finite abstract capped graph. It does not decide reachability of the infinite family of all Q divisible by X^303, which is the remaining threshold problem.

## 4. Status and next edge

The graph enumeration uses the existing compressed exact grammar; the two potential inequalities and the sharp witness cycles have been independently executed locally with an equivalent implementation. Numerical certification by the full source Lean checker is still outstanding. The algebraic inverse and telescoping arguments are paper proofs. The bounds apply to every admissible finite capped history and are not a statistical conjecture.

The immediate mathematical target remains exclusion (or a genuine occurrence) of v_X(P)>=303 on the authentic blank orbit. The inverse cylinders give a finite exact backward filter for candidate polynomial targets, while the growth inequalities bound their admissible ancestry lengths.
