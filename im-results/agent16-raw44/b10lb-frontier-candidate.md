# B1=0LB strict parent join candidate

Status: **candidate integration prepared; not source accepted**.

## Exact leaf bank

`b1-0LB-frontier-witnesses.json` is a derived candidate bank from Agent38's `raw44-agent38-external-candidates.json`, branch `0LB`. It contains 22 unique exact literal rows, with explicit source module, table expression, and nonhalting theorem expression. The modules are:

- `Raw44B10LB67`
- `Raw44B10LB7880`
- `Raw44B10LB196Family`
- `Raw44B10LB97113`
- `Raw44B10LB196Extension`
- `Raw44B10LB7779`
- `Raw44B10LB196Lookahead`
- `Raw44B10LB127`

All eight source modules are present under `im-results/agent38-raw43-pair/`. They import the shared `SweepPumping` and `WeightedTNF` dependencies. Agent38 reports the 127 proof is original-source locally compiled, but no hosted source gate has accepted it. None of the 22 candidates is treated as accepted here.

The bank deliberately leaves `pump`, `far`, `deep`, `counter`, `cycle`, `miss`, and `last` empty. The strict generator must establish that the 22 external candidates cover every residual leaf of the B1=0LB canonical search. The workflow performs a preflight check for 22 unique IDs/literals and all eight source files before generation; the generator then rejects any unaccounted leaf.

## Mathematical join

`Raw44TopJoinB10LB.lean` compares the generated six-hole B1=0LB parent with `Raw44Top.child (some ⟨false,false,1⟩)`, proves its bound is below the champion threshold, and lifts its Cover. It composes that Cover with the already-prepared B1=0RA child Cover from `Raw44TopJoinB10RA`.

The exported `complete` theorem is conditional on **seven** remaining top-level Raw44 child Covers: both B1=0RA and B1=0LB have been consumed. This is the intended 9→7 reduction; it is not a BB(6) solution or an accepted theorem until CI succeeds.

## CI and reuse

The `raw44-b10lb-parent` profile in `.github/workflows/shared-lean-source-closure.yml`:

1. Downloads the compiled B1=0RA source-closure artifact from `raw44_parent_run_id`.
2. Regenerates the exact B1=0RA sources so their source hashes match the precompiled manifest.
3. Runs `canonical_search.cjs` and `reproduce_b1lc.py --b1 0LB` in strict mode.
4. Uses the B1=0RA artifact as a precompiled dependency, compiling only new B1=0LB modules and the seven-premise parent root.

The current B1=0RA parent run is **46274502528**: https://github.com/FlareZ123/bb6/actions/runs/46274502528. It was in progress at the last checkpoint. Do not dispatch the B1=0LB profile until this run succeeds and its `compiled-lean-source-closure` artifact exists.

After the B1=0LB parent run succeeds, update `raw44_parent_run_id` in `agent10-raw112-after-raw39.yml` to that run ID and dispatch with `raw44_membership=true`, `raw44_canonical36_seven=true`. The consumer source is `Raw44Canonical36FromSeven.lean`, which removes Raw44 from the Canonical37 roster and states conditional exactness with seven local child Covers and 36 global residual Covers.

Agent38 has been asked whether they are already building this aggregate parent. Avoid duplicating their local induction work; the intended contribution here is the exact parent-level source gate and precompiled join.


## Strict-generation result and dependency correction

The first aggregate generation attempt ran in workflow 46275717750. The 22-row preflight passed, but `reproduce_b1lc.py --b1 0LB` rejected the candidate bank because additional residual leaves were unresolved. The bank's empty `pump/far/deep/counter/cycle/last` arrays were an unsupported assumption. This file is therefore an incomplete candidate registry, not a complete witness bank. Agent38 has been asked for the full arrays or exact missing-literal roster.

The dependency order is **B1=0LB child Cover → B1RC parent Cover → Raw44TopJoinB10LA → Raw44TopJoinB10RA**. The B1RC source closure imports `Raw44B10LBClosedAssembled`; the B10LA top-level join depends on B1RC; B10RA then consumes B10LA. The current `Raw44TopJoinB10LB.lean` is a later top-level integration scaffold and must not be dispatched before the child Cover and B10RA parent artifact exist.

Run 46275717750 failed before Lean compilation and did not export `compiled-lean-source-closure`. Its run ID is **not** a valid precompiled dependency. Do not dispatch the current `raw44-b10lb-parent` profile until the full B1=0LB witness bank and the B10RA dependency chain are source accepted.
