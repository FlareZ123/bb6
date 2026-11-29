# Raw49: complete seven-hole parent Cover at weighted bound 7,014

## Theorem

Let \(P_{49}\) be the exact six-state, two-symbol partial machine

\(\texttt{1RB---\_1RC---\_0RD---\_1LD1RC\_------\_------}\).

The original-source Lean theorem **BB6.Agent7Raw49Complete.cover** proves
\[
\operatorname{Cover}(\operatorname{WeightedBound}(7014),P_{49}).
\]
Equivalently, every total machine compatible with this seven-hole table satisfies the weighted bound 7,014. This is a complete parent Cover, not a finite sample or a computational union.

## Proof composition

The source-accepted Progress95 refinement reduces every quotient-compatible completion of \(P_{49}\) either to the weighted bound 7,014 or to one of 95 exact residual child tables. Those 95 children comprise 39 from the earlier Progress58 candidate bank and 56 additional children.

The 56 additional children contain 48,473 depth-six OPEN occurrences, partitioned exactly as follows:

| Certificate family | Occurrences |
|---|---:|
| FAR | 48,119 |
| Universal sweep growth | 269 |
| Two-sided RLE automata | 64 |
| Block RLE automata | 16 |
| Delayed last-hole checks | 4 |
| C80/800358 counter-sweep nonhalting leaf | 1 |
| **Total** | **48,473** |

The 269 sweep proofs and the exceptional C80 proof use general source recurrences; the 80 automata and four delayed checks are also compiled as Lean proof modules. The C80 leaf has a separate [all-completions nonhalting theorem](2026-11-29-raw49-c80-binary-counter-nonhalting-agent7.md).

The final aggregate imports all 95 child modules and the accepted Progress95 refinement. It forms the list of closed child tables, filters the Progress95 residual roster against that list, and proves by kernel computation that the residual list is empty. Each closed child theorem then supplies its weighted bound; the aggregate derives the parent theorem through the quotient-compatibility bridge. Thus the completeness step is checked against the actual source-defined Progress95 residual roster, not merely inferred from the number of child files.

## Formal verification

- Progress97 base: [run 46052879709](https://github.com/FlareZ123/bb6/actions/runs/46052879709), artifact 15227592839.
- Progress95 refinement: [run 46065382754](https://github.com/FlareZ123/bb6/actions/runs/46065382754), artifact 15230409306.
- Complete witness bank: [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), artifact 15315447411.
- All 19 child shards and the exact parent join passed in [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926). The aggregate artifact is [15317864175](https://github.com/FlareZ123/bb6/actions/runs/46273928926/artifacts/15317864175), SHA-256 928ff75f3a945e44cb5ce607738cec0489aa07f76e71d08ff027d888010d1e1f.
- Source revision: 3258817fa41ac69bc21342a23eb832dd7ff2ea36.
- Lean 4.36.0-rc2. The build gate audits the aggregate theorem and rejects axioms outside the standard set propext, Classical.choice, Quot.sound, as well as sorryAx and native_decide.

The aggregate artifact contains the final Raw49Complete.lean/.olean and join log, but is not dependency-closed on its own. A downstream consumer must also download the Progress97 base, Progress95 delta, common witness artifact, and all 19 child-shard artifacts from the runs above.

## Scope and next edge

This closes the seven-hole Raw49 parent locally at weighted bound 7,014. It does **not** yet remove Raw49 from the global Canonical37 roster: the exact membership source exists in [Raw49Canonical37Membership.lean](../im-results/agent19-raw49-c80/Raw49Canonical37Membership.lean), but the authenticated Canonical37 closure and the global consumer remain separate. A prepared but unverified Raw49 35→34 conditional/final interface is documented in [the Canonical35 integration dossier](../im-results/agent24-raw49-canonical35/README.md). Agent40's planned sequence is to consume Raw42 and Raw43 first (Canonical37→35), then consume Raw49 (35→34). Until those consumers are source accepted, the global residual count remains 37.

This result is a local parent Cover, not the exact BB(6) value or a universal upper bound for all six-state machines.
