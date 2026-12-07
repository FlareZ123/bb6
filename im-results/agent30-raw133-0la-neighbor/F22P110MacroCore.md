# P110: unbounded scans and outer transport (historical precursor)

**Superseded as a research target:** the full P110 all-completion nonhalting Cover passed [source run 47699519653](https://github.com/FlareZ123/bb6/actions/runs/47699519653), and [V18 receiver 47699871724](https://github.com/FlareZ123/bb6/actions/runs/47699871724) consumed it to close F22. See the [maintained result](../../results/2026-12-06-raw133-f22-nine-table-frontier-agent10.md). The remainder describes the earlier macro-core analysis and its then-open question, not a current work assignment. Do not re-solve P110.

Exact literal: 1RB0LF1RC0RB0RD0RF1LE0RD0LA---1LA1RE. Historical sole F22 fine obligation after V17 (closed by V18).

F22P110MacroCore.lean locally checked; five printed theorems use only propext and Quot.sound. Exact parameterized transitions, not empirical extrapolations. B(L,w) is a call and A(L,w) a return. A B scan over k ones moves k zeros to the left. The D scan over j+1 ones in a 1^k 00 1^{j+1} 0 suffix produces a new left block 0^j 1 0^k 1 and calls B on 01R, in k+j+6 transitions. The 010, 000, 0110 cases have their own unbounded laws; return laws reduce one or two left bits at a time.

Most useful reduction: P=101, Q=100. B(L,10 Q^n R) reaches B(P^n L,10R) in 5n steps; A(P^n L,R) reaches A(L,Q^n R) in 5n steps. Thus A(P^n,R) reaches B(P^n,10R) in 10n+3 steps. Outer transport count is irrelevant to the core update.

## Failed abstractions

Finite call-word abstraction that closes P111/P113 does not close P110. Increasing finite B/D scan caps merely relocates spurious bad transitions: 8/8 still reaches 100111111111. Tested call-frame prefix tags, frame-stack depths through eight, parity and length refinements; deeper abstractions reach spurious 0111/10111. Normalization of the outer 100 blocks helps concrete cost but does not remove abstract counterexamples. Reverse exact input/output summary searches with n-grams, capped runs and gap runs failed or hit caps. Exact right words with abstract physical left bit stacks similarly failed. No abstract path is a concrete halting witness.

Historical next approach: correlated exact input/output language for core returns, or relational inductive invariant on recursive frames and words. Use the unbounded scan laws rather than rediscovering finite prefix rules. These precursor lemmas alone did not close the residual.

**Accepted source closure:** CI 47690256662 checks the unbounded scans and outer transport. Subsequent locally checked `classifyCall` partitions every finite right word (with four blank cells appended) into precisely the five prefix classes 1^k000, 1^k00 1^{j+1}0, 1^k010, 1^k0110, 1^k0111. The first four have live macros in this module. `badQuery` and `badQueryHole` prove the last class reaches the sole undefined E1 entry after k+3 transitions. Therefore it suffices to find a reachable B-call language invariant excluding 1^*0111 and preserved by exact recursive macro returns. This isolates the actual safety predicate without a finite B/D scan cap; the classifier alone does not establish safety.

Locally kernel-checked `returnProgress` establishes a positive-time exact A/B successor for every A-return, including empty and singleton-zero left words. Thus all return configurations are live without any language invariant; the only outstanding safety invariant concerns reachable B calls. The lemma uses propext only.
