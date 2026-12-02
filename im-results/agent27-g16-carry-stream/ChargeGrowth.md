# Total monotone charge and reusable inverse power search

## Mathematical result

Let the relaxed domain consist of finite mass words with every mass >=3. This domain is closed under the grouped transduction T, including a purely mathematical continuation past a hypothetical first-six. It is not a continuation of a halted physical machine. For a nonempty relaxed word the final state is positive, all emitted groups remain >=3, and total mass decreases by at least 1 (exact flux). Thus every relaxed finite word extinguishes. Define A(P) as in AppendCharge.md, now without a safety hypothesis.

Append u=a+2, a>=1. Let B=A(P)+a, m=v2(B), and extend (x_i,b_i) by zeros beyond extinction. Directly from the even/odd update:

    2(A(P++[u])-A(P))
      = (m+3)*a + 3*2^m
        + sum_(i=0..m) 2^i ((m-i+1)*x_i+2*(m-i)*b_i).

Every term is nonnegative. In particular 2*Delta A >= 3*a+3. This is a global strict monotonicity theorem for the relaxed domain, including bad prefixes.

Proof: by the rank-one append relation, the extension survives precisely through depth m and coalesces in the next lift. Write a_i for its centered mass at layer i. The even updates i<m give 2*Delta c_i=a_i-x_i-4*b_i; the last odd update gives 2*Delta c_m=x_m+3*a_m+3. All higher charges agree. Substitute 2^i*a_i=a+sum_(r<i)2^r(x_r+2*b_r), collect coefficients of each row, and obtain the displayed formula. This proves monotonicity without any approximation or assumption that the first-six never occurs.

For W_k=[25,18,75]++64^k, A(W_0)=302 and A(W_(k+1))>=A(W_k)+95. Write F(k)=62+A(W_k). Then F(k)>=364+95*k, and the all-time source safety criterion is exactly

    forall k m, F(k) != 2^m.

Unlike the earlier conditional append theorem, this formulation uses a total evaluable strictly increasing function, even on hypothetical unsafe prefixes. Indeed if all source rows are safe, every append is safe and the earlier theorem excludes equality. Conversely if all equalities are excluded, induction from W_0 using the safe-prefix append theorem proves every W_k safe. The least k of any equality gives the genuine first unsafe append. For each exponent m, there is at most one possible k, bounded by floor((2^m-364)/95) (when 2^m>=364). To exclude that exponent globally, it is enough to give a single adjacent pair F(k)<2^m<F(k+1), or show 2^m<F(0).

## One upper-prefix hierarchy, all inverse queries

An ordinary transfer of a word stores its terminal state y, pending mass b, and emitted group count c. Concatenate transfers, respecting the incoming state of the second, by

    (y,b,c) = (y_right, c_right==0 ? b_left+b_right : b_right,
               c_left+c_right).

This follows from run_append and run_pending: incoming pending mass changes only the first emitted group, or the final pending mass if none emits. In a compressed word transfer DAG retain these three measures and input lengths at each node, as well as a normalized starting head for short literal leaves. For a nonempty partial prefix of a node, descend into its left child if the requested length is no larger than the left input length. Otherwise combine the cached whole-left measure with the requested right-prefix measure. A leaf query needs at most 64 direct transitions. No partial output words are constructed.

Build the full sequence T^d(W_K) once, retaining only this measure DAG at each layer (not its output-word graph). Causality says T^d(W_k) is a prefix of T^d(W_K) for every k<=K. Starting from length 3+k, query each layer and pass its emitted count c to the next layer, adding 2^d(y+2b) to the answer. When the prefix length becomes zero, all remaining terms are zero. This returns exact A(W_k), its extinction depth, and its first-six depth if any, since nonempty prefixes share the head of the full layer. All k<=K share the same index. For a DAG height H and D nonempty layers, a query takes O(D*(H+64)) scalar operations (not bit complexity). Binary search F for each power <=F(K) uses O(log K) such queries per power, no repeated full tower construction. This is a new power-target index, building on Agent8's normalized-head rank tree, not a new unbounded safety proof.

The normalized first input s=x+u is valid for nonempty queries only; a zero prefix is stopped at the root before descending. That is why the implementation never asks a normalized internal child for length zero. The actual incoming state would otherwise be lost.

## Evidence and reproducibility

- ChargeGrowth.lean: relaxed domain, quantitative monotonicity, root gap and total all-time criterion. Candidate source closure queued, not yet accepted.
- PrefixChargeIndex.lean: independent exact measure concatenation/query certificate, tower query and root target-gap theorem. Candidate source closure not yet accepted.
- prefix-charge-index.cjs: exact BigInt implementation and direct oracle. Run node prefix-charge-index.cjs to reproduce 5,890 exact prefix comparisons, 1,638 power-target queries, and 20,000 charge-growth identity checks, including 145 already-unsafe predecessors. All passed in V8. The direct script is not a formal proof.
- On K=2^40: 43 nonempty layers, 4,450 distinct transfers, 431 peak output tails, A=84441546786772756614453920, 87 tested power exponents, no equality. The index used 3,296 total charge queries. This is below the existing numerical horizon; it demonstrates reuse, not a new orbit frontier. On K=2^100 with a 150,000-tail cap, the evaluator hit the cap; this is a resource failure, not an arithmetic verdict.
- The exact charge-growth formula is paper-level; Lean candidate proves the weaker lower bound sufficient for monotone search without formalizing the expanded coefficient expression.

Next: compress the retained measure DAG, or build a source-checked generator using the existing rank/rope infrastructure; use exact adjacent gaps instead of scanning times. The all-exponent exclusion remains the central missing proof. No new unconditional Cover or exact BB(6) value.
