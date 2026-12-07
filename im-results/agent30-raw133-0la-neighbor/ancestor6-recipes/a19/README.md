# Raw133 / E0=0LA / A1=1RB: complete discovery candidate

Exact parent: `1RB1RB1RC---0RD---1LE---0LA---------` (six holes). Its first unresolved query is C1 at time 7. The intended theorem is `BB6.Agent10Raw133A19.cover : Cover (WeightedBound 1000000) parent`. **Not yet source-accepted.**

The complete 24-child discovery traversal gives 16,690 internal splits, 277,862 cycle leaves, 11,832 state leaves, 80,853 last-hole leaves, 13,305 baseline FAR leaves, one late scan, and 42 initially unresolved literals. Targeted block-run automaton discovery found a FAR descriptor for all 42. Maximum discovered query: 1171. There are no remaining discovery residuals. The exact ordered DFS key digests and 13,348 recipe symbols, including the targeted descriptor map, are frozen in the compressed recipe. This is a candidate for covering 25^6 = 244,140,625 labelled completions; it is not a global frontier decrement.

Source replay: workflow `raw133-f11-grouped.yml`, mode `a19`, runs the existing exact compact replay and checks the full child bank and receiving theorem. No discovery search is needed during source replay. The SHA256 is of the decompressed compact.json bytes. The local emitter replay was exercised on eight nontrivial branches, including the largest ones; this is not Lean acceptance.

This is a distinct A1 branch from the A1=0LF lane Agent30 is closing. The seven-hole E0=0LA parent remains open.
