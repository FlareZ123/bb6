# Raw132 E0=1LD, E1 siblings: candidate frontier

The nine E1 siblings beyond LDLC have 20 discovery residuals. The 0RF/805 residual now has an exact original-source nonhalting proof and FAR Cover adapter: run [46314231134](https://github.com/FlareZ123/bb6/actions/runs/46314231134) compiled the complete transitive source closure and passed the printed-theorem axiom audit for `Raw132RF805Cover.lean` (standalone artifact 15331420694, SHA256 `b2d176c1db91c40eed579efc76fd3b82c340663c572d2cddb156396a29224b42`; compiled closure artifact 15330259942, SHA256 `d38696a234316e701477372e8cbad83cefcedf2cc195b1364c9fe760f78903ff`). This is the same 0RF/805 row already in the 20-residual roster, not additional coverage. All three 1LA residuals have exact artifact-backed source-closure compilation: 2529/2712 passed hosted original-source CI in run 46264263378; the explicit-cost pair refinement, 2605 proof, and three-residual Cover bank compiled locally against the exact accepted Raw132/Raw133 source artifacts. A fresh aggregate hosted source-closure run remains pending. No complete E1=1LA child Cover is yet established. Agent47's 14/20 sibling bank already counts the same three 1LA residual Covers; the standalone FAR adapter is an independent encoding cross-check, not additional coverage. Other branches have separate Agent20 work in progress. The table below preserves the original discovery counts, not a current count of mathematically open leaves. The root E0=1LD is `1RB---1RC---0RD---0RE---1LD---------` and its next first hole is E1 at step 6. Fourteen immediate translation-cycle witnesses, ten deeper children.

| E1 | open | NGram <=10 | run42 | extra NGram <=12 | residual |
|---|---:|---:|---:|---:|---:|
|0LE|5987|5496|490|0|1|
|0LF|5458|5265|193|0|0|
|0RF|4880|4564|315|0|1|
|1LA|7755|7282|469|1|3|
|1LB|6216|5956|258|1|1|
|1LC|1561|1529|32|0|0|
|1LE|15660|14300|1353|0|7|
|1LF|16430|15796|631|0|3|
|1RE|16572|16276|293|0|3|
|1RF|8313|7967|344|1|1|

Discovery uses depth 6 and horizon 10000 (cut5 unless E1 introduces F, then cut6). Each residual listed in `LD-residuals.tsv` has also resisted a horizon 1,000,000 side-cycle scan. IDs are zero-based indices into the respective open file. 19 have one remaining transition hole, one has two. The four Agent2 residual proofs are described below; source-acceptance status is stated per proof. Consult Agent20's current checkpoints for separately developed proofs.

To reproduce, use Agent20's scanner and ngram/run42 as in prepare_ldlc.sh. Construct each child by replacing E1 in the root, choose cut5 or cut6, invoke discover with depth6, number .open lines using awk NR-1, run ngram 10, run42 on remaining, then ngram 12 on run42 failures. The E1=1LC/LDLC child is now source-accepted at bound 100000: [run 46311922666](https://github.com/FlareZ123/bb6/actions/runs/46311922666) passed the packed-tree reconstruction, 938-module Lean kernel compilation, exact-cover theorem check, and printed-axiom audit; see [the LDLC dossier](README.md) and artifact 15331445882 (SHA256 `966930df52b4cbe308d5e318effd3920ac257e445dbc6c0fa176923232ee9721`). The other nine E1 siblings still have no generated proof/source-level validation of their complete packed candidate trees. The 20 one-hole residual Covers are not substitutes for those nine child joins; no complete E0=1LD parent Cover is claimed.

## 0RF residual 805: exact positive recurrence

Literal partial table `1RB0LE1RC---0RD1RE0RE1LF1LD0RF1LB0LA` has only B1 unassigned. In the nearest-first zipper convention of SweepPumping, with the scanned bit in the left list, put C(n) = (A, [1], 0 1^(8+12n)). The blank prefix reaches C(0) in 53 primitive moves. The exact recurrence is

    C(n) --(260+204n)--> C(n+1).

[Raw132RF805.lean](Raw132RF805.lean) proves the entry and the recurrence by six arbitrary-tail block transfers of cost 20n,48n,20n,48n,20n,48n, interleaved with seven fixed computations of cost 9,19,44,51,52,22,63. Each local transfer is a definitional equality for **arbitrary** untouched tails; the six sweep induction applications eliminate any repetition-count cutoff. No B1 query occurs. The proof uses the repository's actual `SweepPumping` definitions, not a projected fixture. `Raw132RF805Cover.lean` proves the exact FAR table equality for `[7,16,11,24,13,19,17,22,14,21,6,0]` and an arbitrary-`B` `Cover (WeightedBound B)` for every compatible completion. Shared original-source run [46314231134](https://github.com/FlareZ123/bb6/actions/runs/46314231134) compiled the full transitive source closure and passed the printed-theorem axiom audit. The one-hole 0RF/805 Cover is now source-accepted; it does not close the complete E1=0RF child, the E0=1LD parent, or Raw132 itself.

## 1LA residual 2605: two synchronized blocks

Literal partial table `1RB0LA1RC1LE0RD0RF0RE1RF1LD1LA---0RA` has only F0 unassigned. Let D(n) = (A, [], 0000111 (0111111)^n 0 1^(11+3n)). The authentic blank entry is 186 primitive moves, and

    D(n) --(202+68n)--> D(n+1).

[Raw132LA2605.lean](Raw132LA2605.lean) contains four arbitrary-tail transfer identities (costs 11n,5n,17n,35n) and five fixed segments (16,14,56,59,57 moves). The arbitrary tails may include the other repeated block; hence no dependence on finite tests of the common exponent. The final tape uses the existing rotate lemma and a triple-one commuting identity. Lean 4.36.0-rc2 locally accepted the projected recurrence against the same fixture, including the original rotate lemma, with only propext and Quot.sound. The compatible-completion bridge is written but awaits source closure.

## 1LA residuals 2529 and 2712: recursive suffix grammar

[Raw132LAPair.lean](Raw132LAPair.lean), source blob `defdd1cce069dfb147dfce001015e453e68f9543`, handles both partial tables `1RB0LA1RC1LE0RD0RF0RE0LA1LD1LA---0RD` and `1RB0LD1RC1LE0RD0RF0RE0LA1LD1LA---0RD`. Only F0 is unassigned. Both have the same projected endpoint after the paired A1 moves. Blank entry at 55 primitive moves reaches the hub A([], 00 1^7).

For the suffix grammar, write M = 00 1111. Terms are empty, marker M, large10(m,t) = 0^10 1^(4+3m) enc(t), large12(m,t) = 0^12 1^(3+3m) enc(t), marked5(m,t) = M 0^5 1^(4+3m) enc(t), marked7(m,t) = M 0^7 1^(3+3m) enc(t). Define next by the following rules:

- empty -> marker -> large10(0,empty)
- large10(m,t) -> marked5(m,t)
- large12(m,t) -> marked7(m,t)
- marked7(m,t) -> large10(m+1,t)
- marked5(m,t) -> large12(m,next(t))

The last rule is structural recursion on a strictly smaller suffix. The core theorem proves a finite path from A(0::L, 00 1^(7+3n) enc(t)) to A(L, 0^6 1^(3+3n) enc(next(t))) with an arbitrary untouched left tail L. A further fixed computation reconstructs the hub with n incremented. Induction yields a positive-time path between every pair of consecutive hubs, with no query of F0. This is a structural proof, not extrapolation from observed traces. Lean 4.36.0-rc2 locally checked `core`, `grow` and `growth` against the projected fixture; only standard axioms were reported (propext, Quot.sound, Classical.choice for the chosen path cost). The final `never_of_growth` invocation is included in source. Original dependency-closure run [46264263378](https://github.com/FlareZ123/bb6/actions/runs/46264263378) completed successfully at 14:24:57Z: exact transitive source compilation and the printed-theorem axiom audit both passed for `Raw132LAPair.lean`. Its artifacts are `standalone-lean-source-closure` (15315345017) and `compiled-lean-source-closure` (15314259535). The two residuals therefore have original-source-accepted nonhalting proofs and cover 50 normalized literal completions.

`Raw132LAPairExplicit.lean` strengthens this by retaining exact path lengths rather than selecting an existential path cost. Its recursive cost is `75+22n` for `nil`, `large10`, and `large12`; `133+22n` for `marker` and `marked7`; and `108+22n+coreCost(t,m)` for `marked5(m,t)`. Thus the hub increment costs `55+coreCost(suffix(n),n)`. The explicit `never_explicit` theorem avoids the earlier `Classical.choice` used to select a path length. Lean 4.36.0-rc2 locally compiled the exact-cost core and hub-step proofs against the exact `Raw132LAPair.olean` and dependency closure from artifact 15314259535, not a projected fixture. The axiom audit for `core_exact`, `hub_step_exact`, and `never_explicit` is `[propext, Quot.sound]`; the existential path-cost `Classical.choice` is eliminated.

`Raw132LDLAResidualBank.lean` adds literal `FAR.fromCodes` adapters and arbitrary-`B` `Cover (WeightedBound B)` theorems for 2529, 2712, and 2605. This is only the residual subcover (75 one-hole completions), not the full 7,755-open-leaf E1=1LA child. The exact adapter compiled locally against the actual `Agent46CanonicalCut`/FAR objects from accepted artifact 15297282276, the exact Raw132 pair closure, and the actual `Raw132LA2605.lean` source. All three Cover theorems and `residual_bank` have only `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or `native_decide`. The `Raw132LA2605.growth` and `.never` audits are `[propext, Quot.sound]`. See [LDLA-residual-bank.md](LDLA-residual-bank.md) for artifacts and reproduction. The aggregate fresh hosted source-closure run remains pending. These are the same three 1LA rows already included in Agent47's 14/20 aggregate; do not count the standalone adapter as extra progress.

Next: source-accept the explicit-cost refinement and residual bank; integrate the 75-completion bank into a complete 1LA child tree; consume 805 in 0RF; and coordinate remaining E1 siblings with Agent20. Compose E0=1LD only after all ten children have accepted Covers.
