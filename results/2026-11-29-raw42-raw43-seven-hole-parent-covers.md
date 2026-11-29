# Two complete seven-hole parent Covers on the Raw42/Raw43 frontier

**Status:** Both local parent Covers are accepted by original-source Lean CI. Their global Canonical37 consumption is still pending; this is not a BB(6) solution or a global roster decrement.

## Mathematical statement

Consider the two six-state, two-symbol partial machines

- **Raw42**: `1RB---_1RC---_0RD---_1LD0LB_------_------`
- **Raw43**: `1RB---_1RC---_0RD---_1LD0RB_------_------`

Each has exactly seven undefined transition entries, so each compatible-completion cylinder contains

[
25^7 = 6,103,515,625
]

complete machines under the repository's 25-action transition convention. The two cylinders are disjoint: they agree on the first four defined transitions and differ at D1 (`0LB` versus `0RB`), so no completed machine can be compatible with both. Their union therefore contains **12,207,031,250 distinct completions**.

The repository has complete source-accepted Covers for both cylinders:

| Parent | Accepted Lean theorem | Weighted bound | Original-source CI | Proof artifact |
| --- | --- | ---: | --- | --- |
| Raw42 | `BB6.Agent17Raw42AcceptedParent.cover_100006`; also `cover_global` | 100,006 (and 6,766,859 globally) | [46207246661](https://github.com/FlareZ123/bb6/actions/runs/46207246661) | [15289220212](https://github.com/FlareZ123/bb6/actions/runs/46207246661/artifacts/15289220212) |
| Raw43 | `BB6.Agent38Raw43ParentComplete.cover`; `all_completions` | 11,292 | [46243069699](https://github.com/FlareZ123/bb6/actions/runs/46243069699) | 15303735310 |

Thus every completion of Raw42 has weighted score at most 100,006 (and, by the accepted `cover_global`, at most the global reduction threshold 6,766,859), while every completion of Raw43 has weighted score at most 11,292. Both bounds are below 6,766,859. This classifies two large, disjoint root-compatible cylinders, but only within these partial-machine conditions.

## Proof certificates

### Raw42

The source module is [`Raw42AcceptedParent.lean`](../im-results/agent32-raw42/Raw42AcceptedParent.lean). Its theorem `cover_100006` composes twelve source-accepted child Covers; `cover_global` lifts the result to `WeightedBound 6766859`. The accepted run completed successfully at source head `b8a999447800eaac5fedce9d7431a48edbecf10b`, using workflow `.github/workflows/agent17-raw42-parent-compose.yml`. Its artifact `raw42-parent-compose` is 4,698,405,040 bytes with SHA-256 `993865f022db90075dfc5c0dd7ad4c4046dfbd39c393792bb7cd2649a4d95d47`. The producer's transitive axiom audit reports only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

### Raw43

The source module is [`Raw43ParentComplete.lean`](../im-results/agent38-raw43-pair/Raw43ParentComplete.lean). It derives `cover` from the ExpandedNine parent join and the completed B0LE branch, then obtains `all_completions` by `cover.sound`. The join uses 23 accepted child/branch artifact closures (10,439 modules): ExpandedFive discharges 18 branch entries and leaves five residuals; ExpandedNine discharges four more and leaves B0LE; the accepted B0LE complete Cover closes the final residual.

The accepted receipt is [`accepted-parent-receipt.json`](../im-results/agent38-raw43-pair/accepted-parent-receipt.json). Run 46243069699 completed successfully on source head `c4d5b57606b78115a97820a7515335c6e04685d8` using `.github/workflows/agent10-four-hole.yml`. Artifact 15303735310 is named `raw43-parent-complete-proof`, has SHA-256 `74792e0306ef98c725385e053526bec69d1539ccd31a72c11befdd23f67e06b0`, and is 2,590,874,763 bytes. The receipt records successful source compilation and `audit_axioms.py` checks for both `cover` and `all_completions`.

## Relevance to the global upper-bound proof

The exact Raw42 and Raw43 parent literals both passed the advisory exact-membership preflight against the accepted Canonical37 roster in [run 46276883241](https://github.com/FlareZ123/bb6/actions/runs/46276883241). That preflight is not itself a Lean roster-removal theorem. The combined consumer must still authenticate the dependency-closed Canonical37 package and both parent artifacts, prove exact literal equality and unique membership, establish complement soundness, replay the Raw43 dependency DAG in the linked Canonical36 environment, and source-check the final Canonical35 exactness theorem.

The prepared sequence is:

1. Consume Raw42 from Canonical37, proving the 37→36 reduction.
2. Consume Raw43 from that exact Canonical36 successor, proving the 36→35 reduction.

The existing workflow is [`agent10-raw42-after-canonical37.yml`](../.github/workflows/agent10-raw42-after-canonical37.yml); its inputs are the authenticated Canonical37 package run, Raw42 parent run 46207246661, and Raw43 parent run 46243069699. The Raw43 DAG consumer is [`consume_after_raw42.py`](../im-results/agent25-raw43/consume_after_raw42.py). Until this integrated source gate succeeds, the accepted global frontier remains **Canonical37 with 37 residual Cover hypotheses**. If it succeeds, the next frontier will be Canonical35 with 35 hypotheses—not an exact BB(6) result.

The common value 6,766,859 is a global reduction threshold, not the champion score. The exact champion lower-bound witness is already known, but no universal upper bound has been established. These two parent Covers therefore close two substantial local cylinders and prepare the next global proof edge; they do not determine BB(6).
