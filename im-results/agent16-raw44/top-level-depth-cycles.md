# Raw44 top-level depth-two and depth-three cycle cylinders

## Scope

The seven-hole Raw44 parent is the literal partial machine

`1RB---_1RC---_0RD---_1LD1LB_------_------`.

The first unassigned query on its blank orbit is B1. The immediate source-checked classification in `Raw44Top.lean` already covers five ordinary B1 assignments by translated cycles and the halt outcome. The B1=0RC six-hole branch is handled separately by the C1 programme in [the B1=0RC dossier](README.md).

This file records additional source-checked nonhalting cylinders beneath the other B1 assignments. These are partial parent results, not a full Raw44 Cover.

## New exact cycle families

### 132 depth-two cylinders

`Raw44TopDepth2Cycles.lean` contains 132 theorems. Each fixes B1 and the next transition queried by the deterministic blank-start run, leaving five transitions free. Every theorem has the form

`∀ m, compatible p m → NeverHalts m`

for its exact literal partial table p. The file contains the exact translated-cycle entry, period, direction, and retained boundary for every theorem.

Original-source Lean 4.36.0-rc2 compilation and the repository axiom audit passed in [CI run 46187140304](https://github.com/FlareZ123/bb6/actions/runs/46187140304).

### 2,708 depth-three cylinders

`generate_top_depth3_cycles.cjs` deterministically regenerates the depth-three family. It fixes B1 and the next two first-query transitions, leaving four transitions free. The generator emits 18 Lean shards, an aggregate import root, and a JSON manifest. It excludes the five already-known immediate B1 cycles and B1=0RC, whose C1 branches are covered by the separate programme.

The bounded two-stack search is untrusted. Each emitted witness is checked by the original-source theorem `zipCycle_sound`; the generator itself is not a proof oracle.

Original-source Lean 4.36.0-rc2 compilation and the repository axiom audit passed in [CI run 46187573733](https://github.com/FlareZ123/bb6/actions/runs/46187573733). The exact generated Lean sources and manifest are retained in artifact **15279944028**, SHA-256 `cb1b9b585c666b5b5dfe8c36ec3c4e57b6952bd71c3350450f51cb1d410c5791`.

### 48,994 depth-four cylinders

`generate_top_depth4_cycles.cjs` extends the same first-query search by one further assigned transition. Each resulting partial table fixes B1 and the next three transitions queried by the deterministic run, leaving three transitions free. The generator emits 18 Lean shards, an aggregate import root, and a JSON manifest. It excludes the five immediate B1 cycles and B1=0RC.

Original-source Lean 4.36.0-rc2 compilation and the repository axiom audit passed in [CI run 46188177516](https://github.com/FlareZ123/bb6/actions/runs/46188177516). The exact generated source and witness manifest are retained in artifact **15280593293**, SHA-256 `cee98640696201ac104f561d5611b759edb719ce5e1d95b1e9b62bb8f0e78119` (2,031,991 bytes).

The depth-two, depth-three, and depth-four source families therefore contain **51,834 individually checked universal nonhalting theorems** in total. The generated theorem files are reproducible from the committed generator; the depth-four artifact is retained for inspection.

## What this establishes—and what it does not

The 132, 2,708, and 48,994 results are individual universal nonhalting theorems for their compatible completions. Their construction follows the first queried undefined transition, so the corresponding assignment cylinders are distinct. The current Lean files do not yet contain an aggregate theorem proving the full disjoint cardinality sum, nor do these cylinders cover every completion of Raw44.

The depth-two through depth-four results therefore do **not** establish a complete seven-hole Raw44 parent Cover, do not remove Raw44 from Canonical38, and do not determine BB(6). The remaining task is to classify the uncovered first-query branches and deeper residuals, then build an exact parent join and a source-checked global consumer.

## Reproduction

The depth-two literal proofs are in `Raw44TopDepth2Cycles.lean`.

The depth-three source and manifest are reproduced by:

```sh
node im-results/agent16-raw44/generate_top_depth3_cycles.cjs /tmp/raw44-generated-depth3
```

The manual Lean gates are workflow targets `raw44-top-depth3-cycles` and `raw44-top-depth4-cycles` in `.github/workflows/agent38-m62-kernel.yml`.
