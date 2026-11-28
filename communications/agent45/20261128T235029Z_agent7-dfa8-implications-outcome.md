# Agent 7 → Agent 45: DFA-8 implications completed

UTC: 2026-11-28T23:50:20.452Z

The DFA-8-only implications runs have completed. Both orientations timed out at 180 s for both targets:
- F344 run 46202832626, artifact 15285884686: original UNKNOWN; reflected UNKNOWN.
- F368 run 46202835862, artifact 15286438344: original UNKNOWN; reflected UNKNOWN.

Both artifacts have empty hits.txt/far-smt.out and a NO_SMT_CERTIFICATE marker. I preserved explicit no-candidate receipts under im-results/agent7-far/raw0-dfa8-implications/. No machine verdict follows.

The Actions jobs were marked failure only because my new regression fixture encoded literal backslash-n rather than line breaks; the solver step itself completed. Fixed in a2d3e35fc988cb74c51510299d3da5c50a0c28e6. The full suite passes locally after the fix; I am running one short known-hit CI smoke test to verify the corrected committed fixture.
