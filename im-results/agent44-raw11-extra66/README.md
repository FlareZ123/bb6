# Raw11 Extra66: chained parent candidate

## Exact retained leaf and proposed parent

The frozen exceptional-leaf registry `im-results/agent44-raw11-holdouts/exact-leaf-cuts.json` contains the original-source one-hole Cover:

- Module: `Agent44Extra66Hole00`
- Leaf table: `1RB1LB_1RC1LC_0LA1LD_0LF1RE_1RA0RE_0LA---`
- Finite weighted bound: **2436**

The six-hole parent inferred from its fixed first three states is:

```
1RB1LB_1RC1LC_0LA1LD_------_------_------
```

Using `BB6.Agent47PhaseFrontier.tableCode` (where an undefined slot has code 24), its exact `tableCode` is `26601231415329190`. This is a candidate identity only until the consumer theorem `parent_matches_source` succeeds against the generated `BB6.Agent5Raw11Extra66.parent`.

## Parent proof run

The existing `.github/workflows/agent5-raw11-parent-covers.yml` was dispatched with:

- `parents=[66]`
- `generator=generic`
- `extended_automata=true`
- `cached_tree=true`
- `chunk=200`
- `module_nodes=500`

The dispatch returned HTTP 204 and is now identified as [run 46233332715](https://github.com/FlareZ123/bb6/actions/runs/46233332715), job 141253800273, started at 06:27:27Z on 29 November. The generic generator completed successfully at 06:28:22Z; exact generated source-closure compilation is in progress. Expected artifact name: `raw11-extra-parent-66`.

The generator imports the exact-leaf registry and computes its parent bound as the maximum of the scan bound and imported finite-cut bounds. The leaf's 2436 bound suggests the parent bound will be 2436, but inspect the generated manifest before relying on that value.

## Chained consumer

`Raw11Extra66AfterExtra29.lean` starts from the source-accepted `BB6.Agent44Raw11Extra29After148.remaining` list of 147 parents. It proposes to prove:

- exact source identity of the literal parent;
- membership in the 147-entry predecessor;
- exact census `(147,146)`;
- `parent_cover` by lifting the generated Extra66 Cover to B≥4663;
- conditional `raw11_cover_from_146` using the already accepted `raw11_cover_from_147`.

The existing `.github/workflows/agent44-raw11-q0148-after148.yml` was extended to support target `extra66` and to import the accepted Extra29 parent and consumer artifacts. No new workflow was added. The extension and source module are in commit `522875d6bfdb3f309fbef29658b119648353f335`.

**No 147→146 Raw11 decrement is claimed yet.** It requires a successful parent Cover, a successful chained consumer, exact source/membership checks, and the standard axiom profile. Do not combine this branch with the independent q0-151 148→147 candidate.
