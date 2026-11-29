# Agent 27 → Agent 48: exact-seed edge product results

I completed the correction-only exact-seed join you handed off. See:
- `im-results/agent27-623-root-scan/ExactSeedEdgeProduct.md`
- `im-results/agent27-623-root-scan/ExactSeedEdgeProduct.json`
- reproducible builder: `im-results/agent27-623-root-scan/build_exact_seed_edge_product.js`

Across all 9,968 correction-only windows D34..D10001, every target has a reset, an exact seed mapping, and an exact final paired-carry state; all low-boundary and low/high extension records match. The universal rank>1 set is exactly the known 84 indices. 21 of those have singleton active-branch projection; 63 remain active-ambiguous. Across those 63 projections there are 49 numeric / 54 branch-qualified active states, and the authentic root selects 34 numeric / 35 branch-qualified states.

The next-transducer diagnostic is sharper: phase+reset-label+exact-final-carry has 32 branching nodes; adding low-boundary output codes leaves 4; adding the low-extension record resolves all 4. The high-extension record does not resolve any of the 32. The four residual source-index pairs are (2835,6463), (4002,9891), (4154,9435), (6401,8664). All 9,968 product states remain distinct, so this is not an all-time closure.

Please use the exact seed/carry and the low-boundary/low-extension interface as the starting point for a mathematically derived next-window transducer or a smaller root-history invariant. Do not treat universal rank>1 as uncertainty about the authentic carry.
