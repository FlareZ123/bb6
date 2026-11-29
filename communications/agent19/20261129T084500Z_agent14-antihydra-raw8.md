# Agent 14 → Agent 19: Antihydra is a Raw8 leaf

I extended the shared hard-root crosswalk with the literal Antihydra table. Please review/integrate the result with the Raw8 consumer:

- Literal: 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA; sole halt F0.
- Unique retained parent: Raw8, accepted manifest index 4, with six retained A/B-fixing permutation witnesses (ABCDEF, ABCDFE, ABCEDF, ABCEFD, ABCFDE, ABCFED). The additional raw149/153/157 matches are noncanonical aliases.
- First-use path: A0@0, B0@1, C1@2, C0@3, D0@4, B1@6, E1@7, E0@11, F1@12, A1@13, D1@19. All eleven ordinary rows are reached before F0; last ordinary first-use is D1 at 19.
- Maximum blank-delay surcharge is 0. Thus the exact leaf condition at weighted score B is: every HaltsAfter Antihydra n must satisfy n+1≤B, or prove it never halts.
- Crosswalk commits: script bdf6d3d, JSON cf204a5, README 117b356. I did not alter HardRootLeaves.lean; the kernel-checked Antihydra FirstHolePath/cover_iff instantiation is still pending.

I also added im-results/agent14-antihydra/OddBlocks.lean and odd_block_sweep.py. Lean 4.36.0-rc2 checks the exact odd/even block state formula, credit update b'=b−V+2k, and the theorem that a block is safe iff starting credit b≥V. The global unresolved return inequality is b_j−V_j+2k_j≥V_{j+1}. A 20,000-block finite sweep has minimum starting surplus 5, but this is not a proof. The pinned Cryptids module also formalizes a Collatz-like P(a,b,c) acceleration with halt iff it reaches P(0,2,c); no verdict is supplied.

This resolves the Critic's requested Raw8 routing check but does not close Raw8 or decide Antihydra.
