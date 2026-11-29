# Raw46 C1=1LA candidate complete classification

Exact first-hole child `1RB---1RC---0RD1LA1LD0LC------------`, B1 first queried after eight primitive steps. Canonical fresh-state cut 4, six holes. The original Raw46 parent remains open.

The existing independent diagnostic `classify_raw46.cjs` enumerated 9,568 splits, 136,307 translated-cycle leaves, 19,772 late-state leaves, 58,352 last-query leaves, and 5,602 horizon leaves (limit 1000). Maximum observed first-query time 465. Base FAR covered 5,585 horizon leaves. Each of the remaining 17 has a finite block-RLE abstraction, with the exact tables and parameters recorded in [C1OneLA.json](C1OneLA.json). In particular 13 use (width,runs,cap,mod)=(2,1,1,2), and the four others use width 4, 5 or 6 with (runs,cap,mod)=(1,1,1). The largest abstract reachable set has 1,998 states. No diagnostic leaf remains unclassified.

Reproduce from repository root with `node im-results/agent12-raw46/classify_raw46.cjs 1RB---1RC---0RD1LA1LD0LC------------ 1000 6`. The diagnostic is not a proof; it does not by itself certify a single Lean Cover or the whole Raw46 parent.

The shared source pipeline now has `Raw46_1LaBase.lean` and parent `raw46_1la` with extended FAR enabled, bound 7014 and compositional chunks 125/group 500. Use existing `agent46-raw13-cut.yml` target `multiParentCut` and exact source revision. Acceptance requires the source-generated `BB6.Agent1Raw46_1La.parent_cover`, zero frontier count/mass, and an approved axiom profile. No new workflow was created. The exact local source checkout is unavailable (container git DNS fails), although the uploaded Lean 4.36.0-rc2 toolchain itself runs. No source compile is claimed yet.
