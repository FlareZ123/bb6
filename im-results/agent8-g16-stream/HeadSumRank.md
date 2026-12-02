# Head-sum normalized transfer and finite backward rank select

**Status:** exact arithmetic theorem kernel-checked locally in a standalone model with the same step/run equations; the original-source [G16MassHeadEval.lean](G16MassHeadEval.lean) wrapper is prepared, not yet accepted. Exact local computation extends the depth-60 candidate to depth 80, independently checked by the rank-one adjacent method. This is not a new source-certified numerical horizon or unconditional G16 Cover.

For any nonempty word u::us and any incoming state x and pending mass a,

    run x a (u::us) = run 0 a ((x+u)::us).

The first step depends solely on x+u, so its state, parity and mass agree; the remaining recursion is identical. In particular a syntactic tail t and the sum s=x+u are a complete transfer key. Moving a pending increment onto the head is an O(1) operation on the pair (head,tail); no recursively bumped copy of the rope is required. For a join of tails l and r with intervening mass v, evaluate the left transfer at s and the right at y_left+v. The existing pending-shift and cat laws then give the entire exact output. This remains true for all states, not only the authentic root.

A transfer also stores an input length n and an output rank count c. At a concatenation the output count is c_l+c_r irrespective of pending mass. To select the j-th emitted group, descend left if j<=c_l; otherwise descend right at j-c_l and add n_l to the returned input index. A literal chunk stores its at-most-64-bit even-emission mask. The return is the *least* input prefix length that produces j emissions: this follows by induction from causal prefix semantics, with exact boundary state at each split. Retain the rank tree alone per depth, not the input/output word graph. Starting from rank one at depth D and selecting backward through the D stored trees gives the exact first-live root prefix, provided the chosen upper prefix survives D. Since rootPrefix k has length 3+k, the selected root index j gives k=max(0,j-3). An extinct upper prefix is an error, not a proof of first-live absence.

[rank-head.cjs](rank-head.cjs) implements this with BigInt arithmetic, exact tail hash-consing and per-tail normalized transfer maps. It checks flux and rank at every transfer. Reproduce with:

    node --max-old-space-size=3000 rank-head.cjs 80

The [receipt](rank-head-receipt.json) gives depth 60, 72 and 80. The depth-80 first-live index is 64831307043025009112072 and first head is 395673394733020594513778. An independent word-keyed one-prefix run on the adjacent shorter index 64831307043025009112071 confirms extinction by depth 79, while the longer has precisely that singleton at depth 80. The candidate sourceRows is **518650456344200072896583**, versus the prior depth-60 candidate 3176688544856037959. This is a 163267x increase in the computational *certificate candidate*, not a new highest native source-time scan. The same first-live index remains valid through depth 84: the centered head is 16*24729587170813787157111, so four unary even lifts leave odd head 24729587170813787157113 and avoid six. This last assertion is exact arithmetic, not a claim about all depths.

The current strongest kernel-accepted source horizon remains 26332125615 rows until the pending adjacent chain compiles. The next edge is an efficient proof-producing head-normalized evaluator and eventually an all-depth root invariant. No finite horizon establishes universal nonhalting.
