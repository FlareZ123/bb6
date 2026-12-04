# H041 exact deficit profile and direct collision index

**Mathematical result, not a holdout decision.** The signed-prefix deficit in [Deficit.md](Deficit.md) is not an arbitrary recursive function. It has a closed form for every valid suffix word, including collisions, terminal 1/3 and finite budgets. This removes the former binary search from the exact accelerated normalizer.

Use A=02, C=00, B=22, P=002. Write p(W) for the initial A-pair count, and F for the suffix-only zero-stop operation defined in [RecursiveBudget.md](RecursiveBudget.md). For a budget of k actually defined F calls, let D_k(W)=max_{0<=j<=k}(j-p(F^j(W))).

## Prefix-profile theorem

Let Q be the maximal initial concatenation of A/C pairs in W. Let alpha=#A in Q, beta=#C in Q, and p0=p(W). Then
```
D_k(W) = -p0                                      (k <= beta)
D_k(W) = max(-p0, ceil((k-beta)/2)-alpha)          (k > beta).
```
In particular if W begins P (and therefore begins one C pair followed by a digit 2), every actual prefix of its normalizing trajectory satisfies p(F^k(W))=ceil(k/2), D_k=floor(k/2). Its complete call count is odd and its normal form begins A^((c+1)/2) followed by a word beginning 2. If W begins a digit 2, the corresponding quantities are floor(k/2), ceil(k/2); the complete call count is even.

**Proof.** Each zero-stop while Q contains an unconverted C changes its first such C to A and leaves the suffix untouched. Therefore p grows by at least one per call, so j-p is nonincreasing until all beta C pairs are converted. The remaining residual, if it can make a further call, begins digit 2. Every successful F call on a residual beginning 2 replaces its first pair by P (using F(BU)=P F(U) when the suffix call exists, or F(20U)=PU); the next call changes the leading C of P to A, leaving another residual beginning 2. Those two calls always occur together. Consequently after m calls on that residual the stable A prefix grows by floor(m/2); the residual begins P on odd m and 2 on even m, neither starting A. Hence j-p = -alpha+ceil((j-beta)/2), nondecreasing there. Taking the maximum over the initial and later segments proves the formula. When the suffix is already normal, there are simply no calls beyond beta. Terminal 1/3 are never rewritten by F and cause no exceptional case.

## Exact crossing index

In the extended alternating rule for G(A^a T) with a>0, the first budget at which D_k(T)>=a, **if it is within the actual available suffix calls**, is
```
k* = beta + 2*(a+alpha) - 1.
```
The initial deficit is nonpositive, and the later ceiling term reaches a for the first time at this k. Thus given any already-computed available count k with D_k>=a, directly evaluate F(T,k*) in place of a binary search. This remains exact for arbitrary-size integers and is an affine expression in symbolic run counts. No assumptions about separated gaps or fixed dimension.

Implemented in deficit_budget.py. The independent literal F check compared 23,580 actual intermediate states, and 70,740 positive-threshold tests, over all 0/2 words of lengths 0..9 with optional terminal 1/3, without discrepancy. The revised numeric evaluator matched all 92 newly computed authentic events from the saved 14038 frontier through 14130, including exact root-return and primitive-clock differences, in 0.121 seconds in local Python (the former search took 21.6 seconds for just the first 50). The proof, not those finite tests, justifies the direct index. Local Lean toolchain archive is incomplete in this invocation (EOCD expects 608,393,796 bytes, two parts total 497,134,882; missing 111,258,914); no kernel certification claimed.

## Actual collision crossed

From frontier14038.json, event 14088 is stop3 with ending pair 23, followed by odd0 (14089), stop3 (14090), odd2 (14091), odd3 (14092). The old penultimate gap 199 was consumed after the intervening leading cycles. At 14092 the last two gaps are 1,901,477,724 and 139,257. No halt at this collision. The new direct evaluator makes it possible to attack the next tail phase without the previous huge-budget binary-search overhead. These are finite trajectory observations, not an all-time safety argument or a Cover.

## Next mathematical edge

Use the universal profile to derive general separated-tail collision identities with exact first crossing; in particular characterize parity of the residual head at a crossing, rather than evaluating all lower-budget prefixes separately. Seek a root-specific invariant excluding the all-pass even terminal event. Prepared odd-3 words can halt (e.g. B B 3), so odd-3 alone is not an invariant.
