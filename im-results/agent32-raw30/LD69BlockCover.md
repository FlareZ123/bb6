# Row 69 — complete three-hole candidate cut

Exact literal `1RB0LC1RC0LB0RD0RE1LB---1LD1RA------` (D1, F0, F1 unassigned). The first D1 query is at ordinary count 1452. Twenty D1 moves admit closed block-pair invariants with both F slots arbitrary. The four remaining ordinary moves 0LF, 1LF, 0RF, 1RF query F0 or F1 at 1453. Expand that exact queried slot into all 25 possibilities.

The 96 second-level ordinary moves partition into 65 block-pair invariants and 31 exact first queries of the sole remaining hole. The longest is 2962 (D1=1RF, F1=0RB, F0 queried). Combined with the root D1 halt and four second-slot halts, the cut covers all 15,625 syntactic literal completions. The final halting branch upper bound, including the terminal delay, is 3000. No inference of nonhalting is made from the 20,000-step search limit.

The block manifest `ld69-block-manifest.json` is independently closed in the C++ search and the existing JS saturation. 85 proof relations use widths 2 (55), 4 (1), 5 (21), 6 (6), and 7 (2), and at most 2,562 joint configurations. The generator and matrix workflow check the exact literal tables, every block-pair closure, every first-query endpoint, and the complete 25-way case split at each required node, with the original Lean semantics. The source and final Cover are pending kernel acceptance; no accepted row69 or global roster decrement is yet claimed.

Reproduce: manual workflow `agent32-raw30-ld69-second.yml`, mode `block`, source_ref pinned to the generator commit. Five independent groups emit closure certificates and four two-hole covers; the assembly job imports them and checks `BB6.Agent32Raw30ZeroRELDLate69Cover.cover : Cover (WeightedBound 3000) parent`.
