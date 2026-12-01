# Exact finite mass-word decision by maximal all-even blocks

**Status:** new paper proof and executable exact decision algorithm for every finite good G16 mass word. The source-facing [first-six criterion](MassWordClosure.md) already exists. This accelerates its finite checker; it does not prove the universal root quantifier. The accompanying [Lean module](G16FiniteEvenJump.lean) is kernel-accepted for the core one-layer equivalence and inverse pair identities ([run 46751566637](https://github.com/FlareZ123/bb6/actions/runs/46751566637)); the full matrix algorithm is a paper proof and tested implementation.

## 1. Triangular all-even inverse

For a good word u=(u_1,...,u_L) (first mass at least 5, later masses at least 6), a virgin grouped lift has unchanged length iff all L input phases are even: each even phase emits exactly one group, each odd phase none. With v_0=2, each emitted mass then satisfies

    2 v_j = v_(j-1) + u_j.

Indeed its final state is v_j-2. Conversely, a positive integer solution forces every phase even, by the same state relation inductively. Center the coordinates a_j=u_j-2, b_j=v_j-2, and put b_0=0. Then

    a = A b,       A = 2 I - S,

where S shifts a vector one position to the right, with zero at the first position. On length L, S^L=0. Thus for k>=1

    (A^(-k) a)_j =
      sum_(h=0..j-1) binom(k+h-1,h) 2^(j-1-h) a_(j-h) / 2^(k+j-1).

The truncated negative-binomial expansion is exact because S is nilpotent. It can also be proved directly by multiplying by A and using Pascal's identity, starting with the geometric sum for A^-1.

**Integrality criterion:** k consecutive all-even lifts exist iff every displayed coordinate is integral. Necessity follows by composition. Sufficiency follows because A has integer entries, so all earlier vectors A^(k-i)b are integral, and also equal A^(-i)a. Their coordinates are positive because the negative-binomial coefficients are positive and a is positive. For a safe good input, actual intermediate goodness is inherited from the accepted one-layer GoodWord theorem; the separate head check below avoids stepping through a bad first mass. The criterion is monotone in k. No approximation or probabilistic modular test is used.

## 2. First-hit and extinction algorithm

At each nonempty finite word, let h=u_1-2>=3. If h is a power of two, the first mass is even until it becomes six, irrespective of all other groups. Its exact first-hit depth relative to the current layer is v2(h)-2. Otherwise all-even blocks are safe, since successive first masses are 2+h/2^i until an odd one appears. Their length k is at most v2(h). Binary search the monotone integrality criterion for maximal k, then replace the word by its exact centered image. The next lift contains an odd phase (maximality), hence decreases the word length strictly. Evaluate that one mixed lift directly and repeat. Empty output is permanent extinction.

For any finite good word of length L, the algorithm makes at most L explicitly evaluated mixed lifts and at most L maximal all-even block searches, each using at most O(log(1+v2(h))) exact integrality probes. Each probe costs O(L^2) integer operations on the current vector (bit complexity depends on magnitudes). Depth counters use arbitrary-precision integers. This replaces the existing linear-in-total-mass lift bound for explicit finite words by an exact jump method whose number of ordinary lifts depends only on length. It returns the first six depth, or the first empty depth; it never equates a resource cutoff with extinction.

### Exact inverse consequence

For a fixed output prefix of at least two groups, centered first pair (a,b), the unique k-fold all-even predecessor has first pair

    (2^k a, 2^k b - k 2^(k-1) a).

For k>=1 and a>0, goodness of its second group requires the second centered coordinate >=4, hence k a < 2b. This is a strict, explicit bound on any same-length inverse block once two groups are present. A full reverse cone of the first-six gate has an initial unary doubling ray; after the first length-increasing inverse step, each unchanged-length run is finite with the above pair bound. This does not bound the number of length-increasing inverse steps and so does not by itself establish all-time safety. It is an exact pruning rule for future backward prefix searches.

## 3. Reproduction

[finite-even-jump.cjs](finite-even-jump.cjs) is dependency-free Node code. Run:

    node finite-even-jump.cjs

The exact functions were executed directly in the JavaScript tool runtime before committing. The deterministic test suite compared first-hit/empty depths with the direct unaccelerated transducer on 24,409 finite words (exhaustive short small words plus 2,000 seeded words), and independently compared the all-even block image and length criterion on 2,000 cases. A constructed 100,000-layer all-even prefix was jumped in 17 probes and one ordinary mixed lift, with exact empty depth 100001. The 100,000-step witness is synthetic, not an authentic source horizon. No local Lean executable was available in this invocation (runtime ClientError). The direct whole-word triangular equivalence and inverse pair identities are the kernel-accepted core of this method.

## 4. Authentic application and remaining obligation

The algorithm applies directly to the finite words in the accepted equation

    prefixSafe(15+8*k) iff checkSix((118+64*k)/3, [25,18,75] ++ 64^k).

It is especially useful once a compressed rank certificate has reduced a gigantic source prefix to a short residual mass word with large entries. The exact dyadic-head shortcut also decides the entire remaining finite prefix as soon as its head is a power gate. Neither this speedup nor the inverse block bound alone resolves the universal k quantifier or supplies an unconditional Cover for any of the 16 literals. The next substantive target is a genuinely inductive restriction on the length-increasing inverse branches or a proof that no authentic first-head trajectory enters the dyadic ray.
