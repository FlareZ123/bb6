# Three unconditional five-hole Raw133 Covers and a six-hole receiving cut

**Theorem (3 December 2026).** Put
`P = 1RB0LF_1RC---_0RD---_1LE---_0LA---_------` and let P[t] set F1 to t. In the repository's weighted convention the following Covers hold unconditionally:
- `Cover (WeightedBound (2^280)) P[1LA]`, theorem `BB6.Agent10Raw133Join5.five_hole_cover`.
- `Cover (WeightedBound 1000000) P[0RA]`, theorem `BB6.Agent10Raw133F06.cover`.
- `Cover (WeightedBound 1000000) P[1RA]`, theorem `BB6.Agent10Raw133F1RA.cover`.

Each literal has five unset rows, hence 25^5 = 9,765,625 labelled completions. All three are checked source theorems; no assertion about the true halting time of any individual non-total machine is needed.

**Corollary (exact receiving cut).** The first query of P is F1 at step 6. The cut consumes the above three Covers and two closed cycle branches (0LA and 0LE); the halt choice is bounded directly. The remaining cut has exactly 19 residual tables, each a five-hole literal. Its labelled residual mass is 19*25^5 = 185,546,875, rather than 25^6 = 244,140,625, a decrease of 24%. The declaration `BB6.Agent10Raw133Join6V2.six_hole_cover_of_remaining` proves that weighted Covers at 2^280 for the exact 19 remaining literals suffice for a Cover of P at that bound. `frontier_exact`, `frontier_count` and `frontier_mass` are kernel checked.

## Method

The key new reusable lemma is `BB6.Agent10FARReuse.never_of_choices`. A two-sided automaton invariant has finite abstract configurations and one permitted set of transition actions at each state/symbol row. Check closure for every permitted action, once. For each exact partial table, a separate finite membership test checks its action at each row against those sets. Initial-state membership and closure imply nonhalting for every compatible completion. This permits combining many machine certificates without weakening the soundness obligation. In discovery, quotienting incidence-equivalent automaton states and searching for invariants closed under row unions enlarge certificate reuse. A weighted set-cover heuristic selected 434 invariants for the 1697 original candidates in F1=1LA's four large branches 08/10/13/14; their total joint abstract-state count decreased from 234717 to 75060. All 15 compressed FAR bank shards were kernel accepted. These numbers characterize the certificate generation, not a proof via heuristic search.

Large finite cut checks were replaced by small exact subtrees, with the parent checker proved from child checks and the checked first-hole query. This preserved the same cut semantics and all accepted FAR bank source identities. The parent joins prove the weighted Cover at the actual receiving literal; membership of each exact child is checked, and no residual obligation is dropped. All final proof roots depend only on standard axioms (propext, Classical.choice, Quot.sound).

## Source and accepted receipts

- [FARReuse.lean](../im-results/agent30-raw133-0la-neighbor/FARReuse.lean), accepted [47185488715](https://github.com/FlareZ123/bb6/actions/runs/47185488715); [grouped_far.cjs](../im-results/agent30-raw133-0la-neighbor/grouped_far.cjs); [compositional cut emitter](../im-results/agent30-raw133-0la-neighbor/emit_ancestor.cjs).
- [F1=1LA theorem](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join5.lean), [47190543313](https://github.com/FlareZ123/bb6/actions/runs/47190543313), artifact 15767102839.
- [F1=0RA theorem](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F06.lean), [47190555836](https://github.com/FlareZ123/bb6/actions/runs/47190555836), artifact 15768466307.
- [F1=1RA theorem](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F1RA.lean), [47190587243](https://github.com/FlareZ123/bb6/actions/runs/47190587243), artifact 15767458508.
- [Exact six-hole receiving theorem](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V2.lean), [47192174676](https://github.com/FlareZ123/bb6/actions/runs/47192174676), artifact 15767334076, SHA256 d5b322423d1130106df046da93d521c09ddd97c2eff93ac7daafdb8e2d65e644.
- [Authenticated closure pins](../im-results/agent30-raw133-0la-neighbor/join5-pins.json), [workflow](../.github/workflows/h272-rank-cut.yml), [discovery and detailed handoff](../im-results/agent10-raw133-xor-rle/README.md).

The results are local to P, which lies inside the Raw133 obligation. They do not establish the full Raw133 Cover or remove a parent from the global Canonical37 residual list.
