# Raw19 C1=0LA / A1=1LA

Exact seven-hole child: `1RB1LA1RC---0LC0LA------------------`. Target: `BB6.Agent17Raw19LaLa.cover`, `WeightedBound 30000` for every compatible machine; covers 25^7=6,103,515,625 literal completions if accepted. This is a separate child from Agent1's A1=0RD.

## Complete candidate classification

Canonical first-hole discovery at limit 994 (cut 3) produced 594,793 nodes: 24,788 split, 121,913 last, 387,011 cycle, 25,456 state, and 35,625 initially unresolved. Weighted masses respectively 469,900,975; 18,286,950; 2,070,668,325; 3,473,662,500; 70,996,875. Split mass counts halt alternatives. Sum 6,103,515,625.

Shared finite-stack search closes 35,581 at preset 0, 27 at preset 2, and 15 via exact recipes.tsv (including two new near-run length summaries modulo seven). The final two are one-hole F1 first arrivals at 25,446 and 3,421 live steps (late.tsv). Thus all candidate nodes have dispositions. A bound of 30,000 accommodates both delays. Independent local Lean 4.36.0-rc2 checks accepted all 15 hard nonhalting certificates and both delayed first-hole covers with axioms [propext, Classical.choice, Quot.sound]. Full tree acceptance is pending; discovery counts alone are not a proof.

## Reproduction

Run run_mixed.sh using the same pinned dependencies and shared MixedListCut checker as the A1=0RD sibling. The emitter checks exact preorder, full key equality, state-renaming cut, and embeds the two late first holes. It emits an import DAG of kernel-checked certificates and the source child identity. No native_decide or custom axioms.

The local generator uses a 1,500 cost budget, producing 1,374 modules. Root is R19LaLaRoot.lean. Only after the root theorem succeeds can this entire child be incorporated into Raw19's C1=0LA parent; no Canonical37 decrement is claimed.
