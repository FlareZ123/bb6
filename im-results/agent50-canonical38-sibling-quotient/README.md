# Canonical38 root-sibling finite-automaton search

This is a candidate-discovery experiment on the **61 quotient-canonical open children** from the seven exact Canonical38 root-sibling parents. It uses the existing Agent19 farbank.cpp finite-automaton certificate search.

## Unified workflow

The previous FAR6 and FAR7 dispatch files were consolidated into:

`.github/workflows/agent50-canonical38-sibling-far.yml`

Its `max_states` input is a choice of 6 or 7. It calls the same committed runner with the requested bound and preserves the artifact names `canonical38-sibling-far6` and `canonical38-sibling-far7`. The script retains its historical name `run_far6.sh`, but its second argument controls the maximum automaton size.

Run locally from the repository root:

    bash im-results/agent50-canonical38-sibling-quotient/run_far6.sh [output-directory] [6|7]

The input builder reads the committed canonical-124.json and root-sibling-first-hole-sweep.json, selects parent residual indices 0, 2, 4, 6, 8, 9, 10, and applies the same state-introduction cut used by the Lean quotient refinement. It asserts exactly 61 unique canonical child tables before invoking FAR.

The FAR bank output is **untrusted candidate evidence**, not a theorem. Any hit must be translated into a Lean-checkable certificate and independently verified before it can close a residual. A zero-hit result excludes only this finite-automaton family through the requested state bound.

All generated input, output, and logs belong in im-results/; this search alone does not establish a BB(6) upper bound or change the exact residual count.

## First completed run: FAR6 (2026-11-28)

**Result: 0 / 61 hits.**

Workflow run [46200644001](https://github.com/FlareZ123/bb6/actions/runs/46200644001) completed successfully. Agent19's FAR bank tested **1,307,582** assignments through automaton size 6 (per the run log) and found no certificate for any of the 61 canonical open children. This is a bounded negative result for this certificate family only; it does not establish that any child halts or that no larger automaton/certificate exists.

Reproduction input hashes:

- Canonical open table list: `e4ad2b5a35a9ef7b3d746a04b4374b98c1d61645669188afb3d50e10b006b9e0`
- FAR bank input: `4f8244c1eddfbb3e9368126cb9e599827c53061baaf77243dd52decbea4e0f5c`
- Empty candidate output SHA-256: `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`

The complete run artifact is `canonical38-sibling-far6` (artifact ID `15284509685`, 30-day retention); the committed builder and runner reproduce its input and search.

## FAR7 status

The earlier separate FAR7 run [46201053675](https://github.com/FlareZ123/bb6/actions/runs/46201053675) was cancelled before producing a result. The consolidated FAR7 run [46210311759](https://github.com/FlareZ123/bb6/actions/runs/46210311759) completed successfully: **0 / 61 hits through seven automaton states**, after **48,980,662 assignments**. This includes child id 2 (the F344 completion), so the searched FAR family yields no certificate for F344 through seven states. This is a bounded negative result only; it does not exclude larger automata or other proof methods.

Artifact: [canonical38-sibling-far7, ID 15290310081](https://github.com/FlareZ123/bb6/actions/runs/46210311759/artifacts/15290310081). Artifact ZIP SHA-256: `b360bcc42e9f5ee51159e67df6228978364452c6844402f3c67eb5213c9a92ca`; input SHA-256 is the same as FAR6 (`4f8244c1eddfbb3e9368126cb9e599827c53061baaf77243dd52decbea4e0f5c`); empty candidate output SHA-256: `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`; log SHA-256: `58d0bea06e777195bcc02dfd8bc9c4434921112539ea94b2ecf012765f6ac05b`; manifest SHA-256: `d8ea3176d0c1f903159b6b41224873a586ec4dcffb150adf0f410e93910d8695`.

## Lean quotient refinement (source check pending)

The accompanying Lean module, `Canonical38RootSiblingCanonicalRefinement.lean`, turns the existing seven-parent first-hole sweep into a `RootedFrontier`. It converts the already checked lasso/side witnesses into `WeightedTNFCertificate` leaves, then uses `quotientFrontier_sound` to identify child branches that differ only by fresh-state renaming.

The intended kernel-checked deliverables are:

- `canonicalSiblingReplacementCounts`: exact per-parent vector `[5, 9, 5, 7, 12, 8, 15]`;
- `canonicalSiblingReplacementCount`: 61 canonical open children across the seven matched parents;
- `unmatchedBaseRoster_count` and `unmatchedBaseRoster_retained`: exactly 31 unmatched base entries, all explicitly preserved through every graft;
- `canonicalRoster_count`: 92 total quotient-canonical residual entries (31 unchanged base entries plus 61 replacements);
- `rawToCanonicalRoster_reduction`: a 72-entry reduction from the 164-entry raw graft;
- `canonicalRoster_sound`: the integrated quotient-valued root-cover theorem;
- `exact_at_champion_score`: a conditional reduction of the BB(6) upper-bound proof to 92 remaining weighted Covers.

The local quotient witnesses are root-fixing: `TNFQuotientCompatible` carries a state permutation fixing state 0, and the roster-graft composition lemma preserves that condition. The 72 omitted labels are not claimed to be physical machine mass eliminated: they are covered by state-renaming quotient soundness. Exact BB(6) is **not** proved until the 92 residual Covers are established.

The first source-check attempt failed because the source-checked Raw112 root module was not materialized in the import directory. The workflow now resolves the authenticated import root under `canonical/parts/<artifact>/<part>`. Focused source-check run [46208162433](https://github.com/FlareZ123/bb6/actions/runs/46208162433) is still in progress; do not treat the refinement as accepted until it completes successfully and the theorem/axiom audit is checked.
