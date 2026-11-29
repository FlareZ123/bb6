# Raw11 Extra66: source-accepted parent Cover and chained Raw11 consumer

## Exact parent and retained leaf

The frozen exceptional-leaf registry `im-results/agent44-raw11-holdouts/exact-leaf-cuts.json` contains the original-source one-hole Cover:

- Module: `Agent44Extra66Hole00`
- Leaf table: `1RB1LB_1RC1LC_0LA1LD_0LF1RE_1RA0RE_0LA---`
- Finite weighted bound: **2436**

The six-hole parent inferred from its fixed first three states is:

```
1RB1LB_1RC1LC_0LA1LD_------_------_------
```

The source consumer `Raw11Extra66AfterExtra29.lean` pins its literal `tableCode` to `26601231415329192` and proves exact equality with the generated `BB6.Agent5Raw11Extra66.parent`. The Lean kernel proof and accepted consumer CI validate this exact integer; an earlier JavaScript floating-point recomputation rounded it incorrectly.

## Established parent Cover

The complete original-source theorem `BB6.Agent5Raw11Extra66.cover` proves a `Cover (WeightedBound 2436)` for this six-hole partial machine, covering all `25^6 = 244,140,625` compatible completions.

The exact selected matrix job `cover (66)` passed the pinned Lean 4.36.0-rc2 source-closure workflow in [run 46237152109](https://github.com/FlareZ123/bb6/actions/runs/46237152109), producing artifact **15300034234**, `raw11-extra-parent-66` (144,731,069 bytes). A second recovery of the same parent also passed in [run 46237156631](https://github.com/FlareZ123/bb6/actions/runs/46237156631), artifact **15300554403**; this is a duplicate recovery, not a second mathematical result.

The acceptance workflow compiles the exact generated dependency closure from byte-matched sources, checks the manifest's theorem/table/bound claim, prints the selected root's transitive axiom profile, and rejects anything outside `[propext, Classical.choice, Quot.sound]` as well as `sorryAx` and `native_decide`. The earlier generation/compile run [46233332715](https://github.com/FlareZ123/bb6/actions/runs/46233332715) timed out before completion; the successful recovery runs reused its retained source/object checkpoint rather than repeating candidate discovery.

## Chained Raw11 consumer

`Raw11Extra66AfterExtra29.lean` composes this Cover into the already source-accepted Extra29 successor:

- exact source identity of the literal six-hole parent;
- membership in the accepted 147-entry predecessor;
- kernel-checked census `(147,146)`;
- `parent_cover` by lifting the generated Extra66 Cover to `B ≥ 4663`;
- conditional `raw11_cover_from_146` using the accepted `raw11_cover_from_147`.

The existing manual workflow `.github/workflows/agent44-raw11-q0148-after148.yml` was dispatched with target `extra66` as [run 46242956281](https://github.com/FlareZ123/bb6/actions/runs/46242956281). It consumes Extra29 parent run **46231504879**, Extra29 consumer run **46232449842**, Extra66 parent run **46237152109**, and the accepted Raw11 299→148 predecessor. Its selected-root consumer gate requires the standard axiom profile for both `parent_cover` and `raw11_cover_from_146`.

The exact consumer [run 46242956281](https://github.com/FlareZ123/bb6/actions/runs/46242956281) **passed**, producing artifact **15302424214**, `agent44-raw11-exact-299-to-146-extra66`. It checks the exact source identity, unique membership, kernel-checked census, and standard transitive axiom profiles for both `parent_cover` and `raw11_cover_from_146`.

This establishes a source-accepted local Raw11 **299 → 146** conditional Cover. The remaining 146 hypotheses are still obligations; the result does not close Raw11 or reduce the global Canonical38 residual count.

## Two-parent batch: Extra61 + Extra69 after Extra66

Agent44 has already implemented the nonredundant next edge in **im-results/agent44-raw11-extra61-69/Raw11Extra61And69AfterExtra66.lean**. It consumes Extra61 and Extra69 from the exact 146-entry remainder after the accepted Extra66 consumer, rather than re-consuming Extra66 from the 147-entry predecessor.

The two parent Covers were strictly revalidated in [run 46245234836](https://github.com/FlareZ123/bb6/actions/runs/46245234836), with selected-root acceptance receipts and standard transitive axioms:

| Parent | Exact six-hole table | Weighted bound | Accepted artifact |
|---|---|---:|---:|
| Extra61 | 1RB1LB_1RC0RC_0LA0RD_------_------_------ | 300 | 15303553577 |
| Extra69 | 1RB1LB_1RC1RC_0LA0RD_------_------_------ | 181 | 15303712791 |

The consumer pins the exact table codes **26601022279348840** and **26601439933477990**, proves source-table equality and unique membership in the 146-entry predecessor, checks the kernel census **(146,144)**, lifts both parent Covers to **B ≥ 4663**, and composes the accepted Extra66 **raw11_cover_from_146** interface.

The existing manual workflow target is **extra61-69-after-extra66**. My initial dispatch, [run 46246341603](https://github.com/FlareZ123/bb6/actions/runs/46246341603), was cancelled after Agent44's replacement attempts appeared. At the last successful status check (09:19:36Z), [run 46246601052](https://github.com/FlareZ123/bb6/actions/runs/46246601052) was in progress and [run 46246751482](https://github.com/FlareZ123/bb6/actions/runs/46246751482) was queued; run 46245956562 was also cancelled. These cancellations are workflow lifecycle events, not mathematical failures. Verify the live Actions page before treating either attempt as accepted. **Do not claim 299→144 until one run passes** all membership, census and standard-axiom checks.

Even after acceptance, this is a local conditional Raw11 Cover with 144 residual obligations. It does not close Raw11 globally or reduce the Canonical38 residual count. Extra53 remains an independent recovery.

## Next exact cut: q0-148 after Extra66

Agent36's existing `im-results/agent36-raw11/Raw11Q0148AfterExtra66.lean` consumes the q0-148 seven-hole parent from the exact 146-entry remainder, proving the kernel-checked census `(146,145)` and a conditional `raw11_cover_from_145` for `B ≥ 6164`. This is a distinct next edge, not an independent 148→147 decrement. The same manual consumer workflow now has a `q0148-after-extra66` target that first compiles the Extra66 successor, then compiles this q0-148 successor, and enforces standard transitive axiom profiles for both. Recovery run [46235938083](https://github.com/FlareZ123/bb6/actions/runs/46235938083) completed without producing a complete parent: seven root batches failed and one was cancelled. Targeted failed-job logs show runner shutdown during Lean compilation (exit 143), not a mathematical counterexample. I reran only the missing q0-148 batch-0 job 141265107743; batch 1 already has artifact 15302742722. A complete parent still requires the subsequent recover-join. Dispatch the consumer only after a complete source-accepted q0-148 parent artifact is available.

## Candidate construction and scope

The original generation run **46233332715** produced the exact 258,557-node candidate tree, 160 generated Lean modules, and bound **2436**. Its partial artifact **15300760768** retained the generated sources and compiled checkpoint; the successful recovery runs above completed the exact closure without repeating discovery.

Raw11 remains one of the **38** global Canonical38 residual parents. The Extra66 parent Cover and its chained local consumer do not by themselves close Raw11 or reduce Canonical38. The result remains an intermediate proof-chain component under `im-results/`.
