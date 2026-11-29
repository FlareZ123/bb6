# Raw54 E1=1RD: certified upper bound for a six-hole cylinder

The partial machine `1RB---_1RC---_0RD---_1LD0LE_---1RD_------` has an original-source Lean 4.36.0-rc2 Cover at weighted bound 100000, encompassing 25^6 = 244140625 physical transition-table completions. This is an upper bound, not an exact threshold or a global Raw54 removal.

The proof partitions the E0 hole into halt and 24 ordinary moves. Thirteen ordinary branches are discharged by direct FAR; eleven use checked first-hole partitions with exact residual-key inclusion in the 671-key certified ledger. The aggregate theorem is `BB6.Agent8Raw54.ChoiceRootClosed.cover`. Its source closure and standard-axiom gate succeeded in [run 46228050992](https://github.com/FlareZ123/bb6/actions/runs/46228050992), [artifact 15297620000](https://github.com/FlareZ123/bb6/actions/runs/46228050992/artifacts/15297620000), SHA-256 `6f85d2bf2934f2ec402558edd55774c710bee9b39b18154a34a2d3cc8721873a`.

The authenticated source/object assembly reuses accepted branch proof artifacts; see [the complete receipt dossier](../im-results/agent8-raw54/E1OneRD.md). This closes one of the twelve residual hypotheses in the previously accepted eight-child Raw54 root theorem, after lifting its bound to 100000. Eleven other non-cycle children still require whole-child Covers.
