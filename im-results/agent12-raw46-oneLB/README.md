# Raw46 / C1=1LB canonical child

**Status: candidate classification; no source-accepted child Cover yet.** The exact parent is `1RB---_1RC---_0RD1LB_1LD0LC_------_------`, TNF cut 4, six unknown slots. At 1000 ordinary transitions and 256-step translated-cycle lookback, canonical first-hole enumeration gives 4,549 splits, 84,500 cycle leaves, 18,789 final-hole leaves and 1,319 open leaves. Highest discovered weighted halt bound is 398, attained as a candidate by `1RB1LE_1RC1RE_0RD1LB_1LD0LC_0RB0LF_HHH1LA` (397 defined moves, zero initial delay). No accepted maximality claim.

The open-list order and SHA256 are pinned in [spec.json](spec.json). Of 1,319 open leaves, 1,294 admit FAR witnesses (1,256 through four DFA states, 38 more through five). Each bank word is reversal flag followed by the flattened DFA transitions; bank index uses 0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz. The 25 zero-index leaves consist of 23 one-/two-block symbolic growth candidates and two genuinely unresolved nested-sweep machines:

- `1RB1LF_1RC0RE_0RD1LB_1LD0LC_---1RF_1LA0RB`
- `1RB0LE_1RC1RE_0RD1LB_1LD0LC_0RB0LF_---1LA`

FAR searches through six accessible DFA states found no witness for these two. That is a bounded certificate-search result, not a nonhalting verdict. The first nested machine returns to state A at a new left extreme with all-one right stacks of lengths 5, 11, 23, 47; the second revisits state E at a right extreme with all-one interior growth. Both need a universal return/induction theorem.

## Reproduction and next proof step

Use Agent 2's [enumerator](../agent2-tnf-raw99/enumerate.cpp), then traverse its tree in move order, keeping children satisfying `j%6 <= cut` and incrementing cut on equality. The resulting canonical open list has the pinned hash; local enumeration pruned the discarded siblings directly. Use the existing [FAR mask generator](../agent31-three-hole-tnf/generate_four_hole.py) to turn each bank entry into source-checkable masks; use [one-block](../agent31-three-hole-tnf/generate_sweeps.py) and [multi-block](../agent10-tnf-multipump/multi.py) generators to emit quantified sweep equations for the 23 candidates, extending event windows if necessary. The discovery algorithm tested boundary pairs within 40 events among the first 150, insertion lengths up to 32, and symbolic sweep candidates preserving opaque tails. Reuse [Raw48's canonical checker](../agent10-raw48-c1rb/ZipCanonicalAudit.lean) and [Agent12's Raw46 root](../agent12-raw46/Raw46Root.lean). No new workflow is required merely to discover a candidate.

All counts are local computational discovery. FAR, growth and full canonical audit must be checked in Lean before promotion; both nested machines remain open. This child is distinct from Agent10's C1=0RB work. It does not yet remove Raw46 from the accepted Canonical38 roster.
