# Raw139 E1=0RD / D0=0RA — complete candidate bank

Exact six-hole parent `[7,24,11,24,14,24,1,16,24,13,24,24]`. Independent head-relative two-BigInt replay using the tracked `discover-d0.js` algorithm, cutoff 140, FAR dimension ≤2, yields 12,179 ordinary split nodes, 219,916 translated cycles, 56,950 last-hole leaves, 2,189 small FAR leaves and 1,063 extra leaves. The cardinality check is 1 + 23 × 12,179 = 280,118 leaves. All 1,063 extra leaves have recipes: 1,045 block-FAR (one reflected, two width-3) and 18 final-hole queries. Longest query: index 657, primitive time 276, C1 (slot 5). Proposed weighted bound **282** includes one halt transition and at most five incoming blank-delay steps.

`census-d0ra0-packed.json` stores the exact ordered-open SHA-256 (compact JSON), count vector, losslessly packed recipe indices and exceptional exact queries. `emit-d0ra0.py` checks the ordered original replay, decodes every recipe, and delegates to the existing `emit.py` original Lean checker. No search is needed for reproduction. The source workflow is `agent3-onelb-compose.yml` with child_code=E1D0ZeroRA and an exact source_sha.

**Untrusted candidate only.** No source-accepted parent or global residual decrement until the complete original dependency closure and axiom audit pass.
