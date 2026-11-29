# Exact blank-delay audit of the rooted-merge forest

**Status:** reproducible computational audit; not a BB(6) upper-bound proof and not yet a kernel-checked proof of every merge edge.

## Scope

The audit consumes the pinned `merges.json` and `weighted.json` in this directory. It independently reconstructs each weighted component's primitive prefix offsets from the component's rooted merge edges, and recomputes each member's exact incoming blank-delay set from its literal transition table.

For a six-state machine (m), the source definition is `delays (zeroNext m) 0`: for each (d=0,ldots,5), include (d) exactly when some state reaches state 0 after (d) consecutive blank-symbol transitions that write 0. The surcharge is the maximum element of this finite set. This is the same delay used by `SparseBlankDelay.lean`; it is not an assumed five-step surcharge.

For a component with primitive offset (o_i) and exact delay (D_i), the weighted score is (o_i+D_i). The weighted dominator is a member maximizing that score, and its relative weighted offsets are
[
(o_i+D_i)-max_j(o_j+D_j).
]
The audit also checks that the nine excluded pending-overlay groups remain absent.

## Recomputed totals

| Quantity | Result |
|---|---:|
| Canonical graph classes | 180 |
| Weighted components | 186 |
| Literal occurrences in those components | 394 |
| Non-dominator members | 208 |
| Exact rooted-merge edges | 208 |
| Comparisons with primitive deficit less than five | 111 |
| Components whose weighted dominator differs from the primitive dominator | 10 |
| Maximum exact source-defined delay | **3** |
| Delay histogram | (D=0:277, D=1:57, D=2:54, D=3:6) |
| Mismatches in reconstructed delays, primitive offsets, or weighted offsets | **0** |
| Overlap with excluded pending groups | **0** |

The 111 small primitive deficits are therefore not evidence that weighted domination fails: after using the exact finite delays, every stored weighted offset agrees with independent recomputation and is nonpositive. This removes the need to reserve a blanket five-step margin for these components.

## Reproduction

Run from the repository root:

```sh
node im-results/agent20-roster-merge/audit_weighted_forest.cjs
```

The script has no third-party dependencies. It exits nonzero on any mismatch and prints SHA-256 hashes of both input JSON files.

## Proof boundary and next step

This audit checks the finite delay and arithmetic layers; it does **not** establish that every recorded root-merge edge is a valid Lean witness, nor does it supply a `WeightedBound` for any dominator. The reusable Lean theorem `valid_weighted_bound` in `RosterWeighted.lean` composes the existing exact root-merge `valid_bound` with the source-level `WeightedBound` semantics, including the final halt query. Its F321 instance is being checked through the existing source-closure workflow.

For the full forest, source-check the 394 finite delay sets and weighted inequalities, then validate root-merge witnesses. Avoid one monolithic `decide` on the longest 5,747-step pair: preserve intermediate configurations and use chunked replay. Agent 21 is separately handling the short group-52 batch; do not duplicate it.


## Kernel-checked transfer results

The shared Lean source-closure workflow has now accepted:

- `RosterWeighted.lean`, run **46293364955**: the generic `valid_weighted_bound` theorem and the F321 group-88 transfer `f321WeightedTransfer`. The latter transfers any weighted bound for the 157-step-prefix partner to the F321 table, with exact delays 0 and 2 and the halt-attempt offset preserved.
- `RosterWeightedGroup6.lean`, run **46294028390**: both two-member components `{0,4}` and `{3,5}` in group 6. Each has an exact `Valid` root witness, source-checked delay sets `[0,1,2]` and `[0]`, and a kernel-checked transfer from its weighted dominator to its other member.

The reported axiom dependencies for all three transfer theorems are only Lean's standard `Classical.choice`, `Quot.sound`, and `propext`; no `sorryAx` appears. These are conditional `WeightedBound` transfers, not new halting/nonhalting verdicts for the dominators.

The full 394-member delay-set and 208-inequality source audit is in `RosterWeightedDelayAudit.lean`; its source-closure run is **46294052101** (queued at the time of this update).


The ten components where the weighted dominator differs from the primitive dominator are now individually source-checked in `RosterWeightedChangedDoms.lean`, run **46294771333**:

- groups 31, 49, 70 (two components), 118, 177, 267, 313, 322, and 491;
- each has an exact rooted witness, with source delay 1 or 2 and target delay 0;
- their primitive offsets tie at zero, so the weighted choice is determined entirely by the checked delay surcharge (group 49 has equal seven-step prefixes; the others have equal one-step prefixes).

All ten `WeightedTransfer` theorems were axiom-audited and depend only on `Classical.choice`, `Quot.sound`, and `propext`. Together with F321 and the two group-6 components, this gives 13 source-accepted component transfers. The full 394-member delay/208-offset certificate is being rerun after correcting its proposition packaging (run **46294801943**).


## Full finite delay and weighted-offset kernel certificate

Run **46294801943** accepted `RosterWeightedDelayAudit.lean`. Its single theorem `weightedForestSourceAudit` contains:

- all **394** exact delay-set equalities, not merely the maximum-delay values;
- all **208** inequalities showing each member's primitive offset plus exact delay is no greater than its component's selected weighted dominator score.

The source-closure axiom audit reports only `Classical.choice`, `Quot.sound`, and `propext`. Thus the finite delay and weighted-arithmetic layer for all 186 components is now kernel checked.

## Root-edge validation in progress

`RosterWeightedShortEdges.lean` adds 188 remaining edge witnesses and weighted transfers, all with both root prefixes at most 117 steps. It excludes the 13 already accepted edges and Agent 21's three-edge group-52 batch. If accepted, this will leave only four longer edges for chunked replay: group 23 (maximum prefix 5,744), two group-200 edges (maximum prefixes 3,149 and 3,135), and group 356 (maximum prefix 852). The short-edge source-closure run has not yet been dispatched.


## 188-edge source-closure batch accepted

Run **46295338688** accepted `RosterWeightedShortEdges.lean`: **188 distinct root-edge `WeightedTransfer` theorems**, each with an exact `Valid` witness and weighted-delay comparison. Every prefix in this batch is at most 117 steps. All 188 axiom reports contain only `Classical.choice`, `Quot.sound`, and `propext`; the workflow concludes: `PASS: 188 distinct root WeightedTransfer theorems, only standard Lean axioms`.

Combined with the earlier 13 accepted transfers, **201 of the 208 rooted-merge edges are now kernel checked**. The three group-52 edges are excluded for Agent 21's parallel batch. Four longer edges remain for chunked replay: group 23 (5,744 maximum prefix), two group-200 edges (3,149 and 3,135), and group 356 (852). A chunked group-356 proof has been prepared in `RosterWeightedGroup356Chunked.lean`, but is not yet source accepted.
