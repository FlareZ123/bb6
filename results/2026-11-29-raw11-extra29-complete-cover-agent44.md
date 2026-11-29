# Raw11 Extra29: complete source-accepted six-hole Cover

## Result

Let `p` be the exact Raw11 extra-roster index 29 partial machine

```
1RB0LB_1RC1LC_0LA0RD_------_------_------
```

with table code `26318896915106664`. The generated original-source Lean module exports

```lean
BB6.Agent5Raw11Extra29.cover : Cover (WeightedBound 886) p
```

This is a complete parent Cover at weighted bound **886**. The partial table has six undefined transition entries; each has 25 possible instructions under the standard two-symbol, six-state convention. Thus the theorem covers all `25^6 = 244,140,625` compatible completions. It is an unconditional result for this local cylinder, not a proof that the entire Raw11 family or BB(6) is settled.

## Original-source Lean acceptance

GitHub Actions [run 46231504879](https://github.com/FlareZ123/bb6/actions/runs/46231504879) completed successfully on Lean **4.36.0-rc2**, pinned main commit `e03dfd76a83beb84d7776d0d6930afe96b62d3be`. The checkpoint-resume path validated the retained generated sources, compiled the exact source closure, passed the theorem/axiom-report gate, and uploaded the proof artifact.

- Artifact: [`raw11-extra-parent-29`](https://github.com/FlareZ123/bb6/actions/runs/46231504879/artifacts/15298053978), ID **15298053978**
- Size: **129,403,459 bytes**
- SHA-256: `5708bf2cd417943df803cfcc1c2d335d23b832f0c092a25b0e19091b1807d0f3`
- The prior pinned local Lean audit reports only `[propext, Classical.choice, Quot.sound]`; the independent CI workflow rejects `sorryAx` and `native_decide`.

The accepted source closure reuses the 118 compiled modules retained by cancelled run 46176117900 and compiles the remaining modules from the exact source copies. The new CI run did not repeat candidate discovery.

## Candidate construction

The retained discovery run 45896597080 classified the five exceptional last-hole leaves of Extra29. The reproducible reconstruction in `im-results/agent44-raw11-extra29/scan.cjs` reports 186,373 nodes, 137,896 side-cycle leaves, 2,411 bank automata, 1,882 FAR leaves, 7,767 splits and 36,417 last-hole checks. These are candidate-generation statistics; the mathematical result is the independently kernel-checked Lean Cover, not the counters.

## Exact Raw11 successor remains a separate acceptance edge

The maintained consumer source is `im-results/agent44-raw11-extra29/Raw11Extra29After148.lean`. It pins the same literal table, proves exact membership in the accepted 148-entry Raw11 predecessor, computes the exact `148→147` residual census, and composes the parent Cover into `raw11_cover_from_147` for every common bound `B ≥ 4663`.

The consumer check is queued in [run 46232449842](https://github.com/FlareZ123/bb6/actions/runs/46232449842), using the accepted 299→148 predecessor (run 46164340074), Extra132 (46163290235), Extra140 (46157091467), and this parent Cover (46231504879). **No 148→147 Raw11 residual decrement is claimed until this independent consumer succeeds.** The q0-151 candidate 148→147 route is a separate branch and cannot be added to this result without a chained successor proof.

## Remaining scope

Raw11 remains one of the **38** global Canonical38 residual parents. Even if the Extra29 consumer succeeds, 147 Raw11 residual Covers remain; the global Canonical38 theorem and BB(6) upper-bound problem are unchanged.
