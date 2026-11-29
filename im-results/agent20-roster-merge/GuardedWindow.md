# Context-guarded macro weighted transport

## Status
The pinned community snapshot (1,073 literal occurrences) has an earlier source-accepted conditional reduction to 684 obligations. A new state-pair/window guard gives 53 additional forest transfers and a **candidate** reduction to 631. The first concrete guard certificate (H007, indices 9→8 zero-based) is source accepted by [Lean run 46319550202](https://github.com/FlareZ123/bb6/actions/runs/46319550202); the complete composed source is in [8fb74f7e](https://github.com/FlareZ123/bb6/commit/8fb74f7e9d6288627125adb78381f2cb943c4d9c), with [run 46319938282](https://github.com/FlareZ123/bb6/actions/runs/46319938282) pending at checkpoint. Five further potential certificates give a candidate 626; source committed at ac8591ce, validation pending. This does not decide any selected machine or close a Canonical37 parent.

## Argument
Let the relation require equal absolute head and tape, and an admissible pair of control states together with the centered radius-r tape word. For each admissible triple choose positive macro lengths a,b. Both local executions must halt exactly at their respective ends, or finish with the same head and same updated window. Every newly centered word consistent with the overlap must be admissible at the new states. This universal completion condition makes the local certificate valid for arbitrary outside tape, rather than just a finite observed trajectory. If each a≤b, induction on the remaining halting time transports a halt of the first machine to one of the second with no smaller clock. Reflection and exact blank-prefix matching transfer this result to the rooted machines, with the appropriate incoming blank-delay offset.

For potential P on admissible triples, require a≤b+P at terminal rules and a+P(next)≤b+P(current) for every compatible next word at nonterminal rules. Telescoping gives t₁≤t₂+P(root); the root-prefix/blank-delay inequality absorbs the initial credit. The finite search uses a capped least fixed point of the nonnegative max-over-successors cost operator, then independently replays the extracted proof rows. The cap is a search restriction only, not a mathematical hypothesis on the Turing run.

## Files and reproduction
- `guarded-window.cjs`: fixed-point search and independent replay; radius 3, local limit 24.
- `guarded-window-witnesses-{0-400,400-1000,1000-1828}.json`: 105 candidate certificates from 1,828 ordered within-group pairs, 3,581 tested orientations, 28,607 proof rows.
- `guarded-window-forest.json`: 93 distinct directed arcs among 684 old seed vertices, 679 SCCs, 631 source SCCs; 53 selected transfers.
- `generate_guarded_forest.cjs`: emits eight source certificate banks and `GuardedRosterReduction.lean`; run from the directory with the pinned `macro-source-scc-index.json` and witness files.
- `GuardedMacro.lean`, `GuardedCertificate.lean`, `GuardedPilotG7.lean`: all-time soundness, exact finite checker, and accepted first witness.
- `guarded-potential.cjs` and `guarded-potential-{0-274,274-548}.json`: 5 further witnesses over 548 ordered pairs, 1,091 orientations, maximum credit 2.
- `GuardedPotential.lean`, `GuardedPotentialCertificate.lean`, `GuardedPotentialCases.lean`, `GuardedPotentialReduction.lean`: potential proof, checker, five instances, 626-obligation composed consumer.

The final root theorem uses exact ordered-list equality at each composition boundary and is conditional on weighted bounds for its selected list. No global BB(6) upper bound follows without resolving remaining machines and supplying exhaustive coverage.
